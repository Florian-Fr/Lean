module

public import TopComb.PseudosphereArrangements.SphereRepresentation
public import TopComb.PseudosphereArrangements.CellBalls

/-!
# Classification of arrangements of pseudospheres

Two arrangements of pseudospheres in spheres are *equivalent* if there is a homeomorphism of the
spheres that carries the pseudospheres of one arrangement to those of the other. In the
sphere of dimension `n` this is the case if and only if the oriented matroids `(E, *, 𝒞)` of the two
arrangements are isomorphic (`PseudosphereArrangement.equivalent_iff_nonempty_iso`). Together with
the existence theorem `exists_pseudosphereArrangement_iso` this is the topological representation
theorem.

The last section is about intersections of closed sides: such an intersection is empty, a sphere or
a ball (`PseudosphereArrangement.iInter_side_eq_empty_or`). So a condition of this kind need not be
a part of the definition of an arrangement. That the additional conditions in the definition of
J. Folkman and J. Lawrence are redundant is a result of A. Mandel.

## References

* J. Folkman, J. Lawrence, *Oriented matroids*, J. Combin. Theory Ser. B 25 (1978), 199–236.
* A. Mandel, *Topology of oriented matroids*, Ph.D. thesis, University of Waterloo, 1982.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

open SignVector OrientedMatroid

/-! ### Change of orientations -/

section Twist

variable {X E I J : Type*} [TopologicalSpace X] [T2Space X] {Z : Set X}

private theorem mul_aux₁ : ∀ (u : ℤˣ) (a : SignType), SignType.sign (u : ℤ) * a = 0 ↔ a = 0 := by
  decide

private theorem mul_aux₂ : ∀ (u : ℤˣ) (a : SignType), SignType.sign (u : ℤ) * a = 1 ↔
    a = SignType.sign (u : ℤ) := by
  decide

private theorem mul_aux₃ : ∀ (u : ℤˣ) (a : SignType), SignType.sign (u : ℤ) * a = -1 ↔
    a = -SignType.sign (u : ℤ) := by
  decide

private theorem unit_aux : ∀ u : ℤˣ, SignType.sign (u : ℤ) ≠ 0 ∧ -SignType.sign (u : ℤ) ≠ 0 := by
  decide

/-- The two sides of a cut can be exchanged. -/
theorem IsCut.unit_mul {j : ℕ} {C : Set X} {g : X → SignType} (h : IsCut j C g) (u : ℤˣ) :
    IsCut j C fun x => SignType.sign (u : ℤ) * g x := by
  refine isCut_of_isBallPair ?_ ?_
  · simpa only [mul_aux₁, mul_aux₂] using h.isBallPair (unit_aux u).1
  · simpa only [mul_aux₁, mul_aux₃] using h.isBallPair (unit_aux u).2

/-- Change of the labels and of the orientations of an arrangement. -/
theorem IsArrangement.twist {σ : X → J → SignType} (h : IsArrangement Z σ) (π : I ≃ J)
    (ε : I → ℤˣ) : IsArrangement Z fun x => twist π ε (σ x) := by
  have h1 := h.comp π
  have h2 : ∀ A, flat Z (fun x => OrientedMatroid.twist π ε (σ x)) A =
      flat Z (fun x i => σ x (π i)) A := fun A => by
    ext x
    exact and_congr_right fun _ => forall₂_congr fun i _ => twist_eq_zero_iff
  refine ⟨fun A hA => ?_, fun A i hA => ?_⟩
  · rw [h2] at hA ⊢
    exact h1.sphere A hA
  · rw [h2] at hA ⊢
    exact (h1.cut A i hA).imp (fun h x hx => twist_eq_zero_iff.2 (h x hx))
      fun ⟨j, hj⟩ => ⟨j, hj.unit_mul (ε i)⟩

omit [T2Space X] in
/-- A connected set without zeros of a cut lies on one side. -/
theorem IsCut.exists_forall_eq {j : ℕ} {C K : Set X} {g : X → SignType} (h : IsCut j C g)
    (hK : IsPreconnected K) (hKC : K ⊆ C) (h0 : ∀ x ∈ K, g x ≠ 0) :
    ∃ s : SignType, s ≠ 0 ∧ ∀ x ∈ K, g x = s := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨1, by decide, by simp⟩
  · refine ⟨g x, h0 x hx, fun y hy => ?_⟩
    have hc : ContinuousOn g K := fun z hz =>
      (tendsto_nhds_of_eventually_eq (h.eventually_eq (hKC hz) (h0 z hz))).mono_left
        (nhdsWithin_mono z hKC)
    exact hK.constant hc hy hx

end Twist

namespace PseudosphereArrangement

variable {I J X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- Two arrangements of pseudospheres are equivalent if there is a homeomorphism of the spaces that
carries the set of the pseudospheres of the first arrangement onto the set of the pseudospheres of
the second arrangement. -/
def Equivalent (𝒜 : PseudosphereArrangement I X) (ℬ : PseudosphereArrangement J X') : Prop :=
  ∃ φ : X ≃ₜ X', (fun S => φ '' S) '' range 𝒜.pseudosphere = range ℬ.pseudosphere

/-- The equivalence in terms of labels: a homeomorphism that carries pseudospheres to
pseudospheres induces a bijection of the index sets. -/
theorem equivalent_iff {𝒜 : PseudosphereArrangement I X} {ℬ : PseudosphereArrangement J X'} :
    𝒜.Equivalent ℬ ↔
      ∃ (φ : X ≃ₜ X') (π : I ≃ J), ∀ i, φ '' 𝒜.pseudosphere i = ℬ.pseudosphere (π i) := by
  refine exists_congr fun φ => ⟨fun h => ?_, ?_⟩
  · have h1 : ∀ i, ∃ j, ℬ.pseudosphere j = φ '' 𝒜.pseudosphere i := fun i =>
      h.subset (mem_image_of_mem _ (mem_range_self i))
    choose π hπ using h1
    refine ⟨Equiv.ofBijective π ⟨fun i i' hii => ?_, fun j => ?_⟩, fun i => (hπ i).symm⟩
    · refine 𝒜.injective (φ.injective.image_injective ?_)
      rw [← hπ, ← hπ, hii]
    · obtain ⟨-, ⟨i, rfl⟩, hi⟩ := h.superset (mem_range_self j)
      exact ⟨i, ℬ.injective ((hπ i).trans hi)⟩
  · rintro ⟨π, hπ⟩
    ext S
    constructor
    · rintro ⟨-, ⟨i, rfl⟩, rfl⟩
      exact ⟨π i, (hπ i).symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨_, ⟨π.symm j, rfl⟩, ?_⟩
      dsimp only
      rw [hπ, π.apply_symm_apply]

variable [Finite I] [Finite J]

omit [Finite J] in
/-- The pseudospheres of an arrangement have a common point if and only if the rank of the oriented
matroid is not the largest possible one. -/
theorem exists_sign_eq_zero_iff {n : ℕ} (𝒜 : PseudosphereArrangement I (UnitSphere n)) :
    (∃ x, 𝒜.sign x = 0) ↔ 𝒜.toOrientedMatroid.rank ≠ n + 1 := by
  have h2 : (∃ x, 𝒜.sign x = 0) ↔ ¬𝒜.IsEssential := by
    rw [← flat_univ_eq_empty_iff, ← Ne, ← nonempty_iff_ne_empty]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, trivial, fun e _ => congrFun hx e⟩,
      fun ⟨x, _, hx⟩ => ⟨x, funext fun e => hx e trivial⟩⟩
  rw [h2]
  exact not_congr ⟨𝒜.rank_toOrientedMatroid, 𝒜.isEssential_of_rank⟩

/-- **Uniqueness.** An isomorphism of the oriented matroids of two arrangements in the sphere of
dimension `n`, given by a bijection `π` of the index sets and changes `ε` of the orientations, is
induced by a homeomorphism of the sphere. -/
theorem exists_homeomorph_of_isSignedIso {n : ℕ} (𝒜 : PseudosphereArrangement I (UnitSphere n))
    (ℬ : PseudosphereArrangement J (UnitSphere n)) {π : I ≃ J} {ε : I → ℤˣ}
    (h : IsSignedIso 𝒜.toOrientedMatroid ℬ.toOrientedMatroid π ε) :
    ∃ φ : UnitSphere n ≃ₜ UnitSphere n, (∀ i, φ '' 𝒜.pseudosphere i = ℬ.pseudosphere (π i)) ∧
      ∀ i u, φ '' 𝒜.side i u = ℬ.side (π i) (ε i * u) := by
  have hu : IsTopSphere n (univ : Set (UnitSphere n)) := ⟨(Homeomorph.Set.univ _).symm⟩
  have h1 := ℬ.isArrangement.twist π ε
  have hσ : ∀ W, (∃ x ∈ univ, 𝒜.sign x = W) ↔
      ∃ x ∈ univ, OrientedMatroid.twist π ε (ℬ.sign x) = W := by
    intro W
    simp only [mem_univ, true_and]
    obtain ⟨V, rfl⟩ := twist_surjective π ε W
    simp only [(twist_injective π ε).eq_iff]
    by_cases hV : V = 0
    · -- the zero vector occurs in both arrangements or in none of them
      rw [hV, twist_zero, exists_sign_eq_zero_iff, exists_sign_eq_zero_iff, h.rank_eq]
    · have h2 := h V
      rw [mem_covectors, mem_covectors, or_iff_right hV, or_iff_right fun h3 =>
        hV (twist_injective π ε (h3.trans twist_zero.symm))] at h2
      exact h2
  obtain ⟨f, hf⟩ := 𝒜.isArrangement.exists_isSignHomeomorph h1 hu hu hσ
  obtain ⟨e, he⟩ := exists_homeomorph_of_bijOn isCompact_univ hf.continuousOn hf.bijOn
  let φ : UnitSphere n ≃ₜ UnitSphere n :=
    ((Homeomorph.Set.univ _).symm.trans e).trans (Homeomorph.Set.univ _)
  have hφ : ∀ x, φ x = f x := fun x => he ⟨x, trivial⟩
  have hs : ∀ x i, SignType.sign (ε i : ℤ) * ℬ.sign (φ x) (π i) = 𝒜.sign x i := fun x i => by
    rw [hφ]
    exact congrFun (hf.sign_eq x trivial) i
  have hside : ∀ x i u, φ x ∈ ℬ.side (π i) (ε i * u) ↔ x ∈ 𝒜.side i u := fun x i u => by
    rw [mem_side, mem_side, ← hs]
    exact mul_side_aux _ _ _
  refine ⟨φ, fun i => ?_, fun i u => ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [φ.injective.mem_set_image, ← sign_eq_zero, ← sign_eq_zero, ← hs, mul_aux₁]
  · ext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [φ.injective.mem_set_image, hside]
where
  mul_side_aux : ∀ (e u : ℤˣ) (a : SignType), (a = 0 ∨ a = SignType.sign ((e * u : ℤˣ) : ℤ)) ↔
      SignType.sign (e : ℤ) * a = 0 ∨ SignType.sign (e : ℤ) * a = SignType.sign (u : ℤ) := by decide

omit [Finite I] [Finite J] in
/-- A homeomorphism that carries pseudospheres to pseudospheres carries the two sides of a
pseudosphere to the two sides of its image. -/
theorem exists_sign_eq (𝒜 : PseudosphereArrangement I X) (ℬ : PseudosphereArrangement J X')
    (φ : X ≃ₜ X') (π : I ≃ J) (hφ : ∀ i, φ '' 𝒜.pseudosphere i = ℬ.pseudosphere (π i)) :
    ∃ ε : I → ℤˣ, ∀ x, OrientedMatroid.twist π ε (ℬ.sign (φ x)) = 𝒜.sign x := by
  have h0 : ∀ x i, ℬ.sign (φ x) (π i) = 0 ↔ 𝒜.sign x i = 0 := fun x i => by
    rw [sign_eq_zero, sign_eq_zero, ← hφ, φ.injective.mem_set_image]
  have key : ∀ i, ∃ u : ℤˣ, ∀ x, SignType.sign (u : ℤ) * ℬ.sign (φ x) (π i) = 𝒜.sign x i := by
    intro i
    obtain ⟨x₀, hx₀⟩ := 𝒜.exists_sign_ne_zero i
    obtain ⟨j, hj⟩ := (𝒜.isArrangement.cut ∅ i ⟨x₀, by simp⟩).resolve_left
      fun h => hx₀ (h x₀ (by simp))
    obtain ⟨y₀, hy₀⟩ := ℬ.exists_sign_ne_zero (π i)
    obtain ⟨j', hj'⟩ := (ℬ.isArrangement.cut ∅ (π i) ⟨y₀, by simp⟩).resolve_left
      fun h => hy₀ (h y₀ (by simp))
    rw [flat_empty] at hj hj'
    -- each open side is mapped into one side
    have h1 : ∀ s : SignType, s ≠ 0 → ∃ t : SignType, t ≠ 0 ∧
        ∀ x, 𝒜.sign x i = s → ℬ.sign (φ x) (π i) = t := by
      intro s hs
      obtain ⟨t, ht, h2⟩ := hj'.exists_forall_eq
        ((hj.isPreconnected_side hs).image φ φ.continuous.continuousOn) (subset_univ _) (by
          rintro - ⟨x, ⟨-, hx⟩, rfl⟩
          rw [Ne, h0]
          exact fun h => hs (hx.symm.trans h))
      exact ⟨t, ht, fun x hx => h2 _ ⟨x, ⟨trivial, hx⟩, rfl⟩⟩
    obtain ⟨t, ht, h2⟩ := h1 1 (by decide)
    obtain ⟨t', ht', h3⟩ := h1 (-1) (by decide)
    -- the two sides are mapped to different sides
    have h4 : t' = -t := by
      refine aux₁ t t' ht ht' fun h => ?_
      obtain ⟨y, -, hy⟩ := hj'.exists_eq (s := -t) (aux₂ t ht)
      obtain ⟨x, rfl⟩ := φ.surjective y
      rcases aux₃ (𝒜.sign x i) with h5 | h5 | h5
      · rw [(h0 x i).2 h5] at hy
        exact aux₂ t ht hy.symm
      · exact aux₄ t ht ((h2 x h5).symm.trans hy)
      · exact aux₄ t ht (h.trans ((h3 x h5).symm.trans hy))
    obtain ⟨u, rfl⟩ := aux₅ t ht
    refine ⟨u, fun x => ?_⟩
    rcases aux₃ (𝒜.sign x i) with h5 | h5 | h5
    · rw [(h0 x i).2 h5, h5, mul_zero]
    · rw [h2 x h5, h5]
      exact (aux₆ u).1
    · rw [h3 x h5, h5, h4]
      exact (aux₆ u).2
  choose ε hε using key
  exact ⟨ε, fun x => funext fun i => hε i x⟩
where
  aux₁ : ∀ t t' : SignType, t ≠ 0 → t' ≠ 0 → t ≠ t' → t' = -t := by decide
  aux₂ : ∀ t : SignType, t ≠ 0 → -t ≠ 0 := by decide
  aux₃ : ∀ t : SignType, t = 0 ∨ t = 1 ∨ t = -1 := by decide
  aux₄ : ∀ t : SignType, t ≠ 0 → t ≠ -t := by decide
  aux₅ : ∀ t : SignType, t ≠ 0 → ∃ u : ℤˣ, SignType.sign (u : ℤ) = t := by decide
  aux₆ : ∀ u : ℤˣ, SignType.sign (u : ℤ) * SignType.sign (u : ℤ) = 1 ∧
    SignType.sign (u : ℤ) * -SignType.sign (u : ℤ) = -1 := by decide

/-- A homeomorphism that carries pseudospheres to pseudospheres induces an isomorphism of the
oriented matroids. -/
theorem exists_isSignedIso (𝒜 : PseudosphereArrangement I X) (ℬ : PseudosphereArrangement J X')
    (φ : X ≃ₜ X') (π : I ≃ J) (hφ : ∀ i, φ '' 𝒜.pseudosphere i = ℬ.pseudosphere (π i)) :
    ∃ ε, IsSignedIso 𝒜.toOrientedMatroid ℬ.toOrientedMatroid π ε := by
  obtain ⟨ε, hε⟩ := 𝒜.exists_sign_eq ℬ φ π hφ
  refine ⟨ε, fun V => ?_⟩
  rw [mem_covectors, mem_covectors]
  refine or_congr ⟨fun h => twist_injective π ε (h.trans twist_zero.symm), fun h => ?_⟩ ?_
  · rw [h, twist_zero]
  · constructor
    · rintro ⟨x, hx⟩
      exact ⟨φ x, twist_injective π ε ((hε x).trans hx)⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := φ.surjective y
      exact ⟨x, (hε x).symm⟩

/-- **Representation theorem, uniqueness.** Two arrangements of pseudospheres in the sphere of
dimension `n` are equivalent if and only if their oriented matroids are isomorphic. -/
theorem equivalent_iff_nonempty_iso {n : ℕ} (𝒜 : PseudosphereArrangement I (UnitSphere n))
    (ℬ : PseudosphereArrangement J (UnitSphere n)) :
    𝒜.Equivalent ℬ ↔ Nonempty (𝒜.toInvolution.Iso ℬ.toInvolution) := by
  rw [toInvolution, toInvolution, InvolutionOrientedMatroid.nonempty_iso_ofOrientedMatroid_iff,
    equivalent_iff]
  constructor
  · rintro ⟨φ, π, hφ⟩
    exact ⟨π, 𝒜.exists_isSignedIso ℬ φ π hφ⟩
  · rintro ⟨π, ε, h⟩
    obtain ⟨φ, hφ, -⟩ := 𝒜.exists_homeomorph_of_isSignedIso ℬ h
    exact ⟨φ, π, hφ⟩

end PseudosphereArrangement

/-! ### Intersections of closed sides -/

private theorem comp_aux : ∀ a b s : SignType, (a = 0 ∨ a = s) → (b = 0 ∨ b = s) →
    ((if a = 0 then b else a) = 0 ∨ (if a = 0 then b else a) = s) := by decide

/-- **Intersections of closed sides.** The set of the points of an arrangement on some closed sides
is empty, a sphere, or a ball. -/
theorem IsArrangement.sep_sides_eq_empty_or {X I : Type*} [TopologicalSpace X] [T2Space X]
    [Finite I] {Z : Set X} {σ : X → I → SignType} (h : IsArrangement Z σ) (B : Set (I × SignType)) :
    {x ∈ Z | ∀ p ∈ B, σ x p.1 = 0 ∨ σ x p.1 = p.2} = ∅ ∨
      (∃ j, IsTopSphere j {x ∈ Z | ∀ p ∈ B, σ x p.1 = 0 ∨ σ x p.1 = p.2}) ∨
      ∃ j D, IsBallPair j {x ∈ Z | ∀ p ∈ B, σ x p.1 = 0 ∨ σ x p.1 = p.2} D := by
  classical
  have := Fintype.ofFinite I
  set K := {x ∈ Z | ∀ p ∈ B, σ x p.1 = 0 ∨ σ x p.1 = p.2}
  rcases K.eq_empty_or_nonempty with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  -- a point with the largest support
  obtain ⟨m, ⟨z, hz, hzm⟩, hmax⟩ : ∃ m, (∃ z ∈ K, {i | σ z i ≠ 0}.ncard = m) ∧
      ∀ x ∈ K, {i | σ x i ≠ 0}.ncard ≤ m := by
    have hfin : ((fun x => {i | σ x i ≠ 0}.ncard) '' K).Finite :=
      (finite_Iic (Nat.card I)).subset (by rintro - ⟨x, -, rfl⟩; exact ncard_le_card _)
    obtain ⟨m, ⟨z, hz, hzm⟩, hmax⟩ := hfin.exists_maximal (h0.image _)
    exact ⟨m, ⟨z, hz, hzm⟩, fun x hx => (le_total _ _).elim id fun h1 =>
      hmax (mem_image_of_mem _ hx) h1⟩
  let A : Set I := {i | ∀ x ∈ K, σ x i = 0}
  have hz0 : ∀ i, i ∉ A → σ z i ≠ 0 := by
    intro i hi hzi
    obtain ⟨x, hx, hxi⟩ : ∃ x ∈ K, σ x i ≠ 0 := by
      by_contra! hcon
      exact hi hcon
    obtain ⟨w, hw, hwc⟩ := h.exists_comp (A := ∅) (x := z) (y := x) (by rw [flat_empty]; exact hz.1)
      (by rw [flat_empty]; exact hx.1) Finset.univ
    have hwc' : ∀ e, σ w e = if σ z e = 0 then σ x e else σ z e := fun e => by
      rw [hwc e (Finset.mem_univ e)]
      by_cases he : σ z e = 0
      · rw [comp_of_eq_zero he, ite_eq_left he]
      · rw [comp_of_ne_zero he, ite_eq_right he]
    have hwK : w ∈ K := ⟨hw.1, fun p hp => by
      rw [hwc']
      exact comp_aux _ _ _ (hz.2 p hp) (hx.2 p hp)⟩
    refine (hmax w hwK).not_gt ?_
    rw [← hzm]
    refine ncard_lt_ncard ⟨fun e he => ?_, fun hsub => ?_⟩
    · have he' : σ z e ≠ 0 := he
      rw [mem_ofPred_eq, hwc', ite_eq_right he']
      exact he'
    · have h1 : σ w i ≠ 0 := by rw [hwc', ite_eq_left hzi]; exact hxi
      exact (hsub h1 : σ z i ≠ 0) hzi
  let F : Finset I := Finset.univ.filter fun i => i ∉ A ∧ ∃ s, (i, s) ∈ B
  have hK : K = closedCell Z σ A F (σ z) := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨hx.1, fun i hi => hi x hx⟩, fun i hi => ?_⟩
      obtain ⟨-, hiA, s, hs⟩ := Finset.mem_filter.1 hi
      have h1 : σ z i = s := (hz.2 _ hs).resolve_left (hz0 i hiA)
      rw [h1]
      exact hx.2 _ hs
    · rintro ⟨⟨hx, hxA⟩, hxF⟩
      refine ⟨hx, fun p hp => ?_⟩
      by_cases hpA : p.1 ∈ A
      · exact Or.inl (hxA _ hpA)
      · have h1 : σ z p.1 = p.2 := (hz.2 _ hp).resolve_left (hz0 _ hpA)
        rw [← h1]
        exact hxF p.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpA, p.2, hp⟩)
  have hzA : z ∈ flat Z σ A := ⟨hz.1, fun i hi => hi z hz⟩
  obtain ⟨j, hj⟩ := h.sphere A ⟨z, hzA⟩
  rcases F.eq_empty_or_nonempty with hF | hF
  · refine Or.inl ⟨j, ?_⟩
    rw [hK, hF]
    simpa [closedCell] using hj
  · refine Or.inr ⟨j, cellBoundary Z σ A F (σ z), ?_⟩
    rw [hK]
    exact h.isBallPair_closedCell hj hF (fun i hi => hz0 i (Finset.mem_filter.1 hi).2.1)
      ⟨z, hzA, fun _ _ => rfl⟩

/-- **Intersections of closed sides of pseudospheres** are empty, spheres, or balls. -/
theorem PseudosphereArrangement.iInter_side_eq_empty_or {X I : Type*} [TopologicalSpace X]
    [T2Space X] [Finite I] (𝒜 : PseudosphereArrangement I X) (B : Set (I × ℤˣ)) :
    ⋂ p ∈ B, 𝒜.side p.1 p.2 = ∅ ∨ (∃ j, IsTopSphere j (⋂ p ∈ B, 𝒜.side p.1 p.2)) ∨
      ∃ j, Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin j)) 1 ≃ₜ
        (⋂ p ∈ B, 𝒜.side p.1 p.2 : Set X)) := by
  have h1 : ⋂ p ∈ B, 𝒜.side p.1 p.2 = {x ∈ univ | ∀ p ∈ (fun p : I × ℤˣ =>
      (p.1, SignType.sign (p.2 : ℤ))) '' B, 𝒜.sign x p.1 = 0 ∨ 𝒜.sign x p.1 = p.2} := by
    ext x
    simp only [mem_iInter, 𝒜.mem_side, mem_ofPred_eq, mem_univ, true_and, forall_mem_image]
  rw [h1]
  exact (𝒜.isArrangement.sep_sides_eq_empty_or _).imp_right fun h =>
    h.imp_right fun ⟨j, _, _, e, _⟩ => ⟨j, ⟨e⟩⟩

end TopComb.PseudosphereArrangements
