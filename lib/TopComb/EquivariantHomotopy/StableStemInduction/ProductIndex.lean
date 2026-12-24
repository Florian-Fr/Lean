module

public import TopComb.EquivariantHomotopy.StableStem.IndexMap

/-!
# Degrees of sums of products of collapse maps

Let `S` and `T` be finite `G`-sets which are embedded in representations `A` and `V`, with disjoint
balls about their points, and let `P` be a subset of `S × T`. Let `f : S^{A ⊕ V} → S^{A ⊕ V}` be a
pointed `G`-map which on the product of the balls about `s` and `t`, for `(s, t) ∈ P`, is the smash
product of the two collapse maps onto these balls, and which has the value `∞` at all other points.
Then `deg f^K` is the number of the elements of `P` which are fixed by `K`
(`TopComb.sphereFixedDegree_eq_card_of_collapse`). This is used for induced maps in T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, IV.(2.15), p. 244.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

/-! ### Restriction of an `H`-map to the fixed points of `H` -/

section Fixed

variable {G W : Type} [Group G] [NormedAddCommGroup W] [DistribMulAction G W] {K : Subgroup G}

/-- The map of the fixed point set `(S^W)^K` given by a pointed `K`-map `f : S^W → S^W`, for a
representation `W` of a group `G ≥ K`. -/
def subgroupFixedMap (f : SphereSelfMap K W) :
    C(MulAction.fixedPoints K (OnePoint W), MulAction.fixedPoints K (OnePoint W)) :=
  ⟨fun x ↦ ⟨f.1 x.1, fun k ↦ (f.1.map_smul k x.1).symm.trans (congrArg f.1 (x.2 k))⟩,
    (f.1.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Homotopic `K`-maps have the same degree on the fixed point set. -/
theorem selfMapDegree_subgroupFixedMap_congr {f f' : SphereSelfMap K W}
    (h : PointedEquivariantHomotopic f f') (n : ℕ) :
    selfMapDegree n (subgroupFixedMap f) = selfMapDegree n (subgroupFixedMap f') := by
  obtain ⟨L, -⟩ := h
  exact selfMapDegree_eq_of_homotopic ⟨{
    toFun := fun p ↦ ⟨L (p.1, p.2.1), fun k ↦
      (L.map_smul p.1 k p.2.1).symm.trans (congrArg (fun x ↦ L (p.1, x)) (p.2.2 k))⟩
    continuous_toFun := (L.continuous.comp (by fun_prop)).subtype_mk _
    map_zero_left := fun x ↦ Subtype.ext (L.apply_zero x.1)
    map_one_left := fun x ↦ Subtype.ext (L.apply_one x.1) }⟩

end Fixed

/-! ### The collapse onto a ball about a fixed point -/

namespace SeparatedPoints

variable {G S V : Type} [Group G] [MulAction G S] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] (a : SeparatedPoints G S V)
  {K : Subgroup G}

/-- The collapse onto the ball about `a(s)`, for a point `s` which is fixed by `K`, as a pointed
`K`-map. -/
def collapseMap {s : S} (hs : ∀ k ∈ K, k • s = s) : SphereSelfMap K V :=
  ⟨⟨⟨a.collapse s, a.continuous_collapse s⟩, fun k x ↦ sphereBallMap_smul a.norm_smul
    (fun h hh ↦ (a.point_smul h s).symm.trans (congrArg a.point (hs h hh))) k 0 x⟩, rfl⟩

/-- The collapse onto a ball is homotopic to the identity. -/
theorem collapseMap_homotopic {s : S} (hs : ∀ k ∈ K, k • s = s) :
    PointedEquivariantHomotopic (a.collapseMap hs) (.id K ∞) :=
  ⟨{ toFun := fun p ↦ sphereBallMap (a.point s) a.radius p.1 p.2
     continuous_toFun := continuous_sphereBallMap (a.norm_point_le s) a.radius_pos a.radius_le
     map_zero_left := fun _ ↦ rfl
     map_one_left := fun x ↦ sphereBallMap_one x
     prop' := fun t k x ↦ sphereBallMap_smul a.norm_smul
      (fun h hh ↦ (a.point_smul h s).symm.trans (congrArg a.point (hs h hh))) k t x },
    fun _ ↦ rfl⟩

end SeparatedPoints

/-! ### The degree formula -/

section Degree

variable {G S T A V W : Type} [Group G] [MulAction G S] [MulAction G T] [Finite S] [Finite T]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A]
  [SMulCommClass G ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V]
  [SMulCommClass G ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction G W]
  [SMulCommClass G ℝ W]

/-- **The degrees of a sum of products of collapse maps.** Let `P` be a set of pairs `(s, t)`. If
`f(x ∧ y) = q_s(x) ∧ q_t(y)` for `(s, t) ∈ P` and `x`, `y` in the balls about `s` and `t`, with the
collapse maps `q_s`, `q_t` onto these balls, and `f` has the value `∞` at the other points, then
`deg f^K` is the number of the elements of `P` which are fixed by `K`. -/
theorem sphereFixedDegree_eq_card_of_collapse (a : SeparatedPoints G S A)
    (b : SeparatedPoints G T V) (φ : (A × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (P : Set (S × T)) (f : SphereSelfMap G W)
    (h1 : ∀ s t, (s, t) ∈ P → ∀ x ∈ a.ball s, ∀ y ∈ b.ball t,
      f.1 (sphereAdd φ (x, y)) = sphereAdd φ (a.collapse s x, b.collapse t y))
    (h2 : ∀ x y, (∀ s t, (s, t) ∈ P → x ∈ a.ball s → y ∉ b.ball t) →
      f.1 (sphereAdd φ (x, y)) = ∞)
    {K : Subgroup G} (hK : 2 ≤ finrank ℝ (repFixed W K)) :
    sphereFixedDegree f K = Nat.card {p : S × T // p ∈ P ∧ (∀ k ∈ K, k • p.1 = p.1) ∧
      ∀ k ∈ K, k • p.2 = p.2} := by
  classical
  let F := MulAction.fixedPoints K (OnePoint W)
  let J := {p : S × T // p ∈ P ∧ (∀ k ∈ K, k • p.1 = p.1) ∧ ∀ k ∈ K, k • p.2 = p.2}
  have := Fintype.ofFinite J
  have hφK : ∀ (k : K) p, φ (k • p) = k • φ p := fun k p ↦ hφ k p
  let q (j : J) : SphereSelfMap K W :=
    sphereSmash φ hφK (a.collapseMap j.2.2.1) (b.collapseMap j.2.2.2)
  have hq (j : J) (x : OnePoint A) (y : OnePoint V) :
      (q j).1 (sphereAdd φ (x, y)) = sphereAdd φ (a.collapse j.1.1 x, b.collapse j.1.2 y) :=
    sphereSmash_sphereAdd φ hφK _ _ (x, y)
  let c (j : J) : C(F, F) := subgroupFixedMap (q j)
  have hc (j : J) : selfMapDegree (finrank ℝ (repFixed W K)) (c j) = 1 := by
    have h3 : PointedEquivariantHomotopic (q j) (.id K ∞) := by
      have h4 := sphereSmash_homotopic φ hφK (a.collapseMap_homotopic j.2.2.1)
        (b.collapseMap_homotopic j.2.2.2)
      rwa [sphereSmash_id] at h4
    rw [← selfMapDegree_id (nonempty_orientation_fixedPoints hK)]
    exact selfMapDegree_subgroupFixedMap_congr h3 _
  let E (j : J) : Set (OnePoint W) := sphereAdd φ '' (a.ball j.1.1 ×ˢ b.ball j.1.2)
  have hEc (j : J) : IsClosed (E j) :=
    (((a.isClosed_ball j.1.1).prod (b.isClosed_ball j.1.2)).isCompact.image
      (continuous_sphereAdd φ)).isClosed
  -- a point of the product of two balls determines its two coordinates
  have hinj {x x' : OnePoint A} {y y' : OnePoint V} (hx : x ≠ ∞) (hy : y ≠ ∞)
      (h : sphereAdd φ (x, y) = sphereAdd φ (x', y')) : x = x' ∧ y = y' := by
    have h3 : sphereAdd φ (x', y') ≠ ∞ := fun h' ↦ by
      rcases (sphereAdd_eq_infty_iff φ _).1 (h.trans h') with h' | h'
      exacts [hx h', hy h']
    have h4 : x' ≠ ∞ ∧ y' ≠ ∞ := not_or.1 fun h' ↦ h3 ((sphereAdd_eq_infty_iff φ _).2 h')
    obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
    obtain ⟨y, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hy
    obtain ⟨x', rfl⟩ := OnePoint.ne_infty_iff_exists.1 h4.1
    obtain ⟨y', rfl⟩ := OnePoint.ne_infty_iff_exists.1 h4.2
    have h5 := φ.injective (OnePoint.coe_injective h)
    exact ⟨congrArg _ (congrArg Prod.fst h5), congrArg _ (congrArg Prod.snd h5)⟩
  have ha {s : S} {x : OnePoint A} (h : x ∈ a.ball s) : x ≠ ∞ := by
    obtain ⟨v, -, rfl⟩ := h
    exact OnePoint.coe_ne_infty v
  have hb {t : T} {y : OnePoint V} (h : y ∈ b.ball t) : y ≠ ∞ := by
    obtain ⟨v, -, rfl⟩ := h
    exact OnePoint.coe_ne_infty v
  have haeq {s s' : S} {x : OnePoint A} (h : x ∈ a.ball s) (h' : x ∈ a.ball s') : s = s' := by
    by_contra h3
    exact disjoint_left.1 (a.disjoint_ball h3) h h'
  have hbeq {t t' : T} {y : OnePoint V} (h : y ∈ b.ball t) (h' : y ∈ b.ball t') : t = t' := by
    by_contra h3
    exact disjoint_left.1 (b.disjoint_ball h3) h h'
  have h3 := selfMapDegree_eq_sum (U := F) (n := finrank ℝ (repFixed W K)) (zero_lt_two.trans_le hK)
    (E := fun j : J ↦ {x : F | x.1 ∈ E j}) (c := c) (y := ⟨∞, fun _ ↦ rfl⟩)
    (fun j ↦ (hEc j).preimage continuous_subtype_val) (fun j j' hj ↦ ?_) (fun j x hx ↦ ?_)
    Finset.univ (f.gMap.fixed K) (fun j _ x hx ↦ ?_) fun x hx ↦ ?_
  · rw [sphereFixedDegree, h3, Finset.sum_congr rfl fun j _ ↦ hc j, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  · refine disjoint_left.2 fun x hx hx' ↦ hj ?_
    obtain ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, he⟩ := hx
    obtain ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, he'⟩ := hx'
    obtain ⟨rfl, rfl⟩ := hinj (ha hx₁) (hb hy₁) (he.trans he'.symm)
    exact Subtype.ext (Prod.ext (haeq hx₁ hx₂) (hbeq hy₁ hy₂))
  · obtain ⟨⟨x₁, y₁⟩, he⟩ := (isCollapse_sphereAdd φ).isQuotientMap.surjective x.1
    refine Subtype.ext (Eq.trans (congrArg (q j).1 he.symm) ((hq j x₁ y₁).trans ?_))
    refine (sphereAdd_eq_infty_iff φ _).2 ?_
    by_cases h4 : x₁ ∈ a.ball j.1.1
    · exact .inr (b.collapse_eq_infty fun h5 ↦ hx ⟨(x₁, y₁), ⟨h4, h5⟩, he⟩)
    · exact .inl (a.collapse_eq_infty h4)
  · obtain ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, he⟩ := hx
    refine Subtype.ext ((congrArg f.1 he.symm).trans ((h1 _ _ j.2.1 x₁ hx₁ y₁ hy₁).trans ?_))
    exact (hq j x₁ y₁).symm.trans (congrArg (q j).1 he)
  · obtain ⟨⟨x₁, y₁⟩, he⟩ := (isCollapse_sphereAdd φ).isQuotientMap.surjective x.1
    refine Subtype.ext ((congrArg f.1 he.symm).trans (h2 x₁ y₁ fun s t hst hx₁ hy₁ ↦ ?_))
    -- the elements of `P` are fixed by `K` if a point of the product of the balls is fixed
    have h4 : ∀ k ∈ K, k • x₁ = x₁ ∧ k • y₁ = y₁ := fun k hk ↦ by
      have h5 : sphereAdd φ (k • x₁, k • y₁) = sphereAdd φ (x₁, y₁) := by
        refine (sphereAdd_smul φ hφ k (x₁, y₁)).trans ?_
        rw [he]
        exact x.2 ⟨k, hk⟩
      obtain ⟨h6, h7⟩ := hinj (ha hx₁) (hb hy₁) h5.symm
      exact ⟨h6.symm, h7.symm⟩
    refine hx ⟨(s, t), hst, fun k hk ↦ ?_, fun k hk ↦ ?_⟩ (Finset.mem_univ _)
      ⟨(x₁, y₁), ⟨hx₁, hy₁⟩, he⟩
    · have h5 := a.smul_mem_ball k hx₁
      rw [(h4 k hk).1] at h5
      exact haeq h5 hx₁
    · have h5 := b.smul_mem_ball k hy₁
      rw [(h4 k hk).2] at h5
      exact hbeq h5 hy₁

end Degree

end TopComb
