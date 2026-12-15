module

public import NeuralCodes.Sweep
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone

/-!
# Lemma 5.9: nerves of open convex sets with convex union

If `W_1, …, W_n ⊆ ℝ^m` are open and convex and their union is convex and nonempty, their nerve
collapses to a point (Lemma 5.9). The proof replaces the `W_i` by polytopes in general position
with the same nerve and applies the sweep (`NeuralCodes.HalfSpaces.paperCollapsible_nerve`):

* a point `p_ν` and a cube around it in `W_ν` for each face `ν` of the nerve;
* the ambient polytope `K`, the convex hull of these cubes, inside the union;
* finitely many cubes covering `K`, each inside some `W_i` (compactness);
* the polytope `Q_i`, the convex hull of the cubes inside `W_i`;
* offsets lowered by a small generic amount, which puts the half-spaces in general position and
  keeps the nerve and the covering (Minkowski–Weyl turns the convex hulls into half-spaces).

## Main results

* `NeuralCodes.HalfSpaces.exists_offsets_gp`: lowering the offsets generically gives general
  position.
* `NeuralCodes.nerveSets`: the nerve of a family of sets.
* `NeuralCodes.lemma_5_9`, `NeuralCodes.lemma_5_9_collapsible`: Lemma 5.9.
-/

@[expose] public section

open Set Finset Filter Topology PreAbstractSimplicialComplex Module

namespace NeuralCodes

section Cubes

variable {m : ℕ}

/-- The closed cube of half side `r` around `x`. -/
def cube (x : E m) (r : ℝ) : Set (E m) :=
  {y | ∀ j, |y j - x j| ≤ r}

theorem norm_sub_le_of_mem_cube {x y : E m} {r : ℝ} (hr : 0 ≤ r) (hy : y ∈ cube x r) :
    ‖y - x‖ ≤ m * r := by
  have hsq : ‖y - x‖ ^ 2 ≤ (m * r) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ j, (y - x) j ^ 2 ≤ ∑ _j : Fin m, r ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := hy j
          rw [PiLp.sub_apply]
          nlinarith [abs_nonneg (y j - x j), sq_abs (y j - x j)]
      _ = m * r ^ 2 := by simp
      _ ≤ (m * r) ^ 2 := by
          have : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos m with h | h
            · simp [h]
            · have : (1 : ℝ) ≤ m := by exact_mod_cast h
              nlinarith
          nlinarith [sq_nonneg r]
  nlinarith [norm_nonneg (y - x), mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hr]

theorem mem_cube_self {x : E m} {r : ℝ} (hr : 0 ≤ r) : x ∈ cube x r :=
  fun j => by simpa using hr

theorem isCompact_cube (x : E m) {r : ℝ} (hr : 0 ≤ r) : IsCompact (cube x r) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : cube x r = ⋂ j, {y : E m | |y j - x j| ≤ r} := by ext; simp [cube]
    rw [this]
    exact isClosed_iInter fun j => isClosed_le
      (((EuclideanSpace.proj j).continuous.sub continuous_const).abs) continuous_const
  · refine (Metric.isBounded_closedBall (x := x) (r := m * r)).subset fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact norm_sub_le_of_mem_cube hr hy

theorem cube_mem_nhds (x : E m) {r : ℝ} (hr : 0 < r) : cube x r ∈ 𝓝 x := by
  have hopen : IsOpen {y : E m | ∀ j, |y j - x j| < r} := by
    have : {y : E m | ∀ j, |y j - x j| < r} = ⋂ j, {y : E m | |y j - x j| < r} := by
      ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt
      (((EuclideanSpace.proj j).continuous.sub continuous_const).abs) continuous_const
  exact Filter.mem_of_superset (hopen.mem_nhds fun j => by simpa using hr)
    fun y hy j => (hy j).le

theorem cube_half_subset_interior {x : E m} {r : ℝ} (hr : 0 < r) :
    cube x (r / 2) ⊆ interior (cube x r) := by
  intro y hy
  have hopen : IsOpen {z : E m | ∀ j, |z j - x j| < r} := by
    have : {z : E m | ∀ j, |z j - x j| < r} = ⋂ j, {z : E m | |z j - x j| < r} := by
      ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt
      (((EuclideanSpace.proj j).continuous.sub continuous_const).abs) continuous_const
  exact interior_maximal
    (show {z : E m | ∀ j, |z j - x j| < r} ⊆ cube x r from fun z hz j => (hz j).le) hopen
    fun j => by linarith [hy j]

/-- A cube inside an open set around each of its points. -/
theorem exists_cube_subset {U : Set (E m)} (hU : IsOpen U) {x : E m} (hx : x ∈ U) :
    ∃ r, 0 < r ∧ cube x r ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨ε / (m + 1), by positivity, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine (norm_sub_le_of_mem_cube (by positivity) hy).trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-- A cube is the convex hull of finitely many points (Minkowski–Weyl). -/
theorem exists_finset_convexHull_eq_cube (x : E m) {r : ℝ} (hr : 0 ≤ r) :
    ∃ S : Finset (E m), convexHull ℝ (S : Set (E m)) = cube x r := by
  have hpoly : Convex.IsCompactPolyhedron (cube x r) := by
    refine ⟨⟨x, mem_cube_self hr⟩, isCompact_cube x hr, ?_⟩
    let g : Fin m ⊕ Fin m → (E m →ᴬ[ℝ] ℝ) := fun s => match s with
      | .inl j => (EuclideanSpace.proj j).toContinuousAffineMap -
          ContinuousAffineMap.const ℝ (E m) (x j + r)
      | .inr j => (-EuclideanSpace.proj j).toContinuousAffineMap -
          ContinuousAffineMap.const ℝ (E m) (r - x j)
    have hconst : ∀ (c : ℝ) (y : E m), (ContinuousAffineMap.const ℝ (E m) c) y = c :=
      fun _ _ => rfl
    have : cube x r = {y | ∀ s, g s y ≤ 0} := by
      ext y
      simp only [cube, mem_ofPred_eq, Sum.forall, g]
      simp only [ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
        hconst, neg_apply, PiLp.proj_apply, abs_le]
      constructor
      · intro h
        exact ⟨fun j => by linarith [(h j).2], fun j => by linarith [(h j).1]⟩
      · rintro ⟨h1, h2⟩ j
        exact ⟨by linarith [h2 j], by linarith [h1 j]⟩
    rw [this]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  obtain ⟨-, S, hS⟩ := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hpoly
  exact ⟨S, hS⟩

end Cubes

section HalfSpaceForm

variable {m : ℕ}

/-- The convex hull of a finite set is an intersection of finitely many half-spaces with nonzero
normals (Minkowski–Weyl). -/
theorem exists_halfSpaces_convexHull (hm : 0 < m) (V : Finset (E m)) :
    ∃ (r : ℕ) (a : Fin r → E m) (c : Fin r → ℝ), (∀ k, a k ≠ 0) ∧
      convexHull ℝ (V : Set (E m)) = {x | ∀ k, inner ℝ (a k) x ≤ c k} := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · set e : E m := EuclideanSpace.single ⟨0, hm⟩ 1
    have he : e ≠ 0 := by
      intro h
      have := congrArg (fun v : E m => v ⟨0, hm⟩) h
      simp [e] at this
    refine ⟨2, ![e, -e], ![-1, -1], fun k => ?_, ?_⟩
    · fin_cases k <;> simp [he]
    · ext x
      simp only [Finset.coe_empty, convexHull_empty, mem_empty_iff_false, false_iff,
        mem_ofPred_eq, not_forall, not_le]
      by_contra h
      push Not at h
      have h0 := h 0
      have h1 := h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_neg_left] at h0 h1
      linarith
  · have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hpoly : Convex.IsCompactPolyhedron (convexHull ℝ (V : Set (E m))) :=
      Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
        ⟨hV.to_set.convexHull, V, rfl⟩
    obtain ⟨-, -, r, l, c, -, hl, heq⟩ :=
      Convex.isCompactPolyhedron_iff_exists_ne_zero_supportingHalfspace.mp hpoly
    refine ⟨r, fun k => (InnerProductSpace.toDual ℝ (E m)).symm (l k), c, fun k h => hl k ?_, ?_⟩
    · simpa using congrArg (InnerProductSpace.toDual ℝ (E m)) h
    · rw [heq]
      ext x
      simp [InnerProductSpace.toDual_symm_apply]

/-- A point in the interior of an intersection of half-spaces with nonzero normals satisfies all
the inequalities strictly. -/
theorem inner_lt_of_mem_interior {r : ℕ} {a : Fin r → E m} {c : Fin r → ℝ} (ha : ∀ k, a k ≠ 0)
    {x : E m} (hx : x ∈ interior {y | ∀ k, inner ℝ (a k) y ≤ c k}) (k : Fin r) :
    inner ℝ (a k) x < c k := by
  have hn := mem_interior_iff_mem_nhds.mp hx
  have hc : Continuous fun t : ℝ => x + t • a k :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hlim : Tendsto (fun t : ℝ => x + t • a k) (𝓝[>] 0) (𝓝 x) := by
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually hn).and eventually_mem_nhdsWithin).exists
  have := ht k
  rw [HalfSpaces.inner_add_smul, real_inner_self_eq_norm_sq] at this
  have : 0 < ‖a k‖ ^ 2 := pow_pos (norm_pos_iff.mpr (ha k)) 2
  have : (0 : ℝ) < t := ht0
  nlinarith

theorem inner_le_of_mem_convexHull {S : Set (E m)} {a : E m} {β : ℝ}
    (hS : ∀ s ∈ S, inner ℝ a s ≤ β) {y : E m} (hy : y ∈ convexHull ℝ S) : inner ℝ a y ≤ β :=
  convexHull_min (t := {z | inner ℝ a z ≤ β}) (fun s hs => hS s hs)
    (convex_halfSpace_le (f := fun z => inner ℝ a z)
      ⟨fun _ _ => inner_add_right _ _ _, fun _ _ => real_inner_smul_right _ _ _⟩ β) hy

theorem eventually_le_sub {u β : ℝ} (h : u < β) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), u ≤ β - δ := by
  have : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < β - u := eventually_lt_nhds (by linarith)
  exact (this.filter_mono nhdsWithin_le_nhds).mono fun δ hδ => by linarith

end HalfSpaceForm

namespace HalfSpaces

variable {m n : ℕ} {ι : Type*} [Fintype ι] (A : HalfSpaces m n ι)

/-- The half-spaces with the offsets replaced by `b'`. -/
def withOffsets (b' : ι → ℝ) : HalfSpaces m n ι :=
  ⟨A.a, b', A.o⟩

/-- Lowering the offsets by a small generic amount puts the half-spaces in general position. -/
theorem exists_offsets_gp {δ : ℝ} (hδ : 0 < δ) :
    ∃ b' : ι → ℝ, (∀ h, A.b h - δ < b' h ∧ b' h ≤ A.b h) ∧ (A.withOffsets b').GP := by
  classical
  -- `Z S`: the offsets for which the boundaries of the half-spaces of `S` share a point
  let R : (S : Finset ι) → (ι → ℝ) →ₗ[ℝ] (↥S → ℝ) := fun S => LinearMap.funLeft ℝ ℝ Subtype.val
  let T : (S : Finset ι) → E m →ₗ[ℝ] (↥S → ℝ) :=
    fun S => LinearMap.pi fun h => (innerSL ℝ (A.a h)).toLinearMap
  let Z : {S : Finset ι // S.card = m + 1} → Submodule ℝ (ι → ℝ) :=
    fun S => (LinearMap.range (T S.1)).comap (R S.1)
  have hZ : ∀ S, Z S ≠ ⊤ := by
    rintro ⟨S, hS⟩ htop
    have hrange : LinearMap.range (T S) = ⊤ := by
      refine eq_top_iff.mpr fun γ _ => ?_
      have hmem : (fun h => if hh : h ∈ S then γ ⟨h, hh⟩ else 0) ∈ Z ⟨S, hS⟩ := by
        rw [htop]; exact Submodule.mem_top
      have hR : R S (fun h => if hh : h ∈ S then γ ⟨h, hh⟩ else 0) = γ := by
        funext h
        simp [R]
      have h2 := Submodule.mem_comap.mp hmem
      rwa [hR] at h2
    have := LinearMap.finrank_range_le (T S)
    rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hS,
      finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top Z hZ
  set b₀ : ι → ℝ := fun h => A.b h - δ / 2
  -- the bad times form a finite set
  set B := ⋃ S, {ε : ℝ | b₀ - ε • w ∈ Z S}
  have hB : B.Finite := by
    refine Set.finite_iUnion fun S => Set.Subsingleton.finite ?_
    intro ε₁ h₁ ε₂ h₂
    by_contra hne
    have hsub : (ε₂ - ε₁) • w ∈ Z S := by
      have := Submodule.sub_mem (Z S) (show b₀ - ε₁ • w ∈ Z S from h₁)
        (show b₀ - ε₂ • w ∈ Z S from h₂)
      convert this using 1
      module
    exact hw S ((Submodule.smul_mem_iff _ (sub_ne_zero.mpr (Ne.symm hne))).mp hsub)
  set W := ∑ h, |w h|
  have hW : 0 ≤ W := Finset.sum_nonneg fun h _ => abs_nonneg _
  set ε₀ := δ / (2 * (1 + W))
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨ε, ⟨hε0, hε1⟩, hεB⟩ := ((Set.Ioo_infinite hε₀).sdiff hB).nonempty
  refine ⟨b₀ - ε • w, fun h => ?_, fun x => ?_⟩
  · have hwh : |w h| ≤ W := Finset.single_le_sum (f := fun h => |w h|)
      (fun h _ => abs_nonneg _) (Finset.mem_univ h)
    have hεw : |ε * w h| < δ / 2 := by
      rw [abs_mul, abs_of_pos hε0]
      calc ε * |w h| ≤ ε * W := mul_le_mul_of_nonneg_left hwh hε0.le
        _ ≤ ε₀ * W := mul_le_mul_of_nonneg_right hε1.le hW
        _ < δ / 2 := by
          rw [show ε₀ * W = δ / 2 * (W / (1 + W)) by simp only [ε₀]; field_simp]
          have : W / (1 + W) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          nlinarith
    have := abs_lt.mp hεw
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b₀]
    constructor <;> linarith
  · by_contra hlt
    replace hlt := not_le.mp hlt
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    refine hεB (Set.mem_iUnion.mpr ⟨⟨S, hcard⟩, ?_⟩)
    refine ⟨x, ?_⟩
    funext h
    have : inner ℝ (A.a h) x = (b₀ - ε • w) h :=
      (mem_act (A := A.withOffsets (b₀ - ε • w))).mp (hS h.2)
    simp only [T, R, LinearMap.funLeft_apply, LinearMap.pi_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply]
    exact this

end HalfSpaces

/-- The nerve of a family of sets: the nonempty sets of indices whose sets have a common point. -/
def nerveSets {n : ℕ} {α : Type*} (W : Fin n → Set α) : PreAbstractSimplicialComplex (Fin n) :=
  nerveOf (fun ν => ⋂ i ∈ ν, W i) fun _ _ hνν' _ hx =>
    Set.mem_iInter₂.mpr fun i hi => Set.mem_iInter₂.mp hx i (hνν' hi)

theorem mem_nerveSets {n : ℕ} {α : Type*} {W : Fin n → Set α} {ν : Finset (Fin n)} :
    ν ∈ nerveSets W ↔ ν.Nonempty ∧ (⋂ i ∈ ν, W i).Nonempty :=
  Iff.rfl

/-- Lemma 5.9 in `ℝ^0`: the nerve is the simplex on the indices of the nonempty sets. -/
theorem lemma_5_9_zero {n : ℕ} (W : Fin n → Set (E 0)) (hne : (⋃ i, W i).Nonempty) :
    PaperCollapsible (nerveSets W) := by
  classical
  have hpt : ∀ y z : E 0, y = z := fun y z => by ext j; exact j.elim0
  set S := univ.filter fun i => (W i).Nonempty
  have heq : nerveSets W = simplex S := by
    refine SetLike.ext fun ν => ?_
    rw [mem_simplex]
    change ν.Nonempty ∧ (⋂ i ∈ ν, W i).Nonempty ↔ _
    refine and_congr_right fun hν => ⟨fun ⟨y, hy⟩ i hi => ?_, fun h => ?_⟩
    · exact Finset.mem_filter.mpr ⟨mem_univ i, y, Set.mem_iInter₂.mp hy i hi⟩
    · obtain ⟨i, hi⟩ := hν
      obtain ⟨y, hy⟩ := (Finset.mem_filter.mp (h hi)).2
      refine ⟨y, Set.mem_iInter₂.mpr fun j hj => ?_⟩
      obtain ⟨z, hz⟩ := (Finset.mem_filter.mp (h hj)).2
      rwa [hpt y z]
  obtain ⟨y, hy⟩ := hne
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  rw [heq, proposition_B_2]
  exact collapsible_simplex ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, y, hi⟩⟩

/-- Lemma 5.9 in `ℝ^m` with `m ≥ 1`. -/
theorem lemma_5_9_of_pos {m n : ℕ} (hm : 0 < m) (W : Fin n → Set (E m))
    (hopen : ∀ i, IsOpen (W i)) (hconv : ∀ i, Convex ℝ (W i)) (hU : Convex ℝ (⋃ i, W i))
    (hne : (⋃ i, W i).Nonempty) : PaperCollapsible (nerveSets W) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨i₀, hx₀i⟩ := Set.mem_iUnion.mp hx₀
  set good : Finset (Fin n) → Prop := fun ν => ν.Nonempty ∧ (⋂ i ∈ ν, W i).Nonempty with hgood
  -- a point of each face of the nerve and a cube around it
  have hpρ : ∀ ν, ∃ p : E m, ∃ ρ : ℝ, 0 < ρ ∧ (good ν → cube p ρ ⊆ ⋂ i ∈ ν, W i) := by
    intro ν
    by_cases hν : good ν
    · obtain ⟨p, hp⟩ := hν.2
      obtain ⟨ρ, hρ, hsub⟩ :=
        exists_cube_subset (isOpen_biInter_finset fun i _ => hopen i) hp
      exact ⟨p, ρ, hρ, fun _ => hsub⟩
    · exact ⟨0, 1, one_pos, fun h => absurd h hν⟩
  choose p ρ hρ hpρ using hpρ
  -- the vertices of the cubes
  have hcv : ∀ (x : E m) (r : ℝ), ∃ S : Finset (E m),
      0 ≤ r → convexHull ℝ (S : Set (E m)) = cube x r := by
    intro x r
    by_cases hr : 0 ≤ r
    · obtain ⟨S, hS⟩ := exists_finset_convexHull_eq_cube x hr
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h => absurd h hr⟩
  choose cv hcv using hcv
  have hmem_cube : ∀ x r v, 0 ≤ r → v ∈ cv x r → v ∈ cube x r := fun x r v hr hv => by
    rw [← hcv x r hr]
    exact subset_convexHull ℝ _ hv
  have hcubeW : ∀ ν, good ν → ∀ i ∈ ν, cube (p ν) (ρ ν) ⊆ W i :=
    fun ν hν i hi y hy => Set.mem_iInter₂.mp (hpρ ν hν hy) i hi
  -- the ambient polytope
  set VK : Finset (E m) := (univ.filter good).biUnion fun ν => cv (p ν) (ρ ν)
  set K := convexHull ℝ (VK : Set (E m))
  have hcubeK : ∀ ν, good ν → cube (p ν) (ρ ν) ⊆ K := fun ν hν => by
    rw [← hcv _ _ (hρ ν).le]
    exact convexHull_mono fun v hv =>
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨ν, Finset.mem_filter.mpr ⟨mem_univ _, hν⟩, hv⟩)
  have hKU : K ⊆ ⋃ i, W i := by
    refine convexHull_min (fun v hv => ?_) hU
    obtain ⟨ν, hν, hvν⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
    have hν' := (Finset.mem_filter.mp hν).2
    obtain ⟨i, hi⟩ := hν'.1
    exact Set.mem_iUnion.mpr ⟨i, hcubeW ν hν' i hi (hmem_cube _ _ v (hρ ν).le hvν)⟩
  have hKc : IsCompact K := VK.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  -- finitely many cubes cover `K`, each inside some `W i`
  have hc : ∀ x : E m, ∃ i : Fin n, ∃ r : ℝ, 0 < r ∧ (x ∈ ⋃ i, W i → cube x r ⊆ W i) := by
    intro x
    by_cases hx : x ∈ ⋃ i, W i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨r, hr, hsub⟩ := exists_cube_subset (hopen i) hi
      exact ⟨i, r, hr, fun _ => hsub⟩
    · exact ⟨i₀, 1, one_pos, fun h => absurd h hx⟩
  choose ic rc hrc hcW using hc
  obtain ⟨t, htK, hcover⟩ := hKc.elim_nhds_subcover (fun x => cube x (rc x / 2))
    fun x _ => cube_mem_nhds x (half_pos (hrc x))
  -- the polytopes of the neurons
  set V : Fin n → Finset (E m) := fun i =>
    ((univ.filter fun ν => good ν ∧ i ∈ ν).biUnion fun ν => cv (p ν) (ρ ν)) ∪
      (t.filter fun x => ic x = i).biUnion fun x => cv x (rc x)
  set Q : Fin n → Set (E m) := fun i => convexHull ℝ (V i : Set (E m))
  have hQW : ∀ i, Q i ⊆ W i := by
    intro i
    refine convexHull_min (fun v hv => ?_) (hconv i)
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with h | h
    · obtain ⟨ν, hν, hvν⟩ := Finset.mem_biUnion.mp h
      obtain ⟨-, hνg, hi⟩ := Finset.mem_filter.mp hν
      exact hcubeW ν hνg i hi (hmem_cube _ _ v (hρ ν).le hvν)
    · obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hxt, rfl⟩ := Finset.mem_filter.mp hx
      exact hcW x (hKU (htK x hxt)) (hmem_cube _ _ v (hrc x).le hvx)
  have hcubeQ₁ : ∀ ν, good ν → ∀ i ∈ ν, cube (p ν) (ρ ν) ⊆ Q i := fun ν hν i hi => by
    rw [← hcv _ _ (hρ ν).le]
    exact convexHull_mono fun v hv => Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨ν, Finset.mem_filter.mpr ⟨mem_univ _, hν, hi⟩, hv⟩))
  have hcubeQ₂ : ∀ x ∈ t, cube x (rc x) ⊆ Q (ic x) := fun x hx => by
    rw [← hcv _ _ (hrc x).le]
    exact convexHull_mono fun v hv => Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, hv⟩))
  -- half-spaces cutting out `K` and the `Q i`
  set Vo : Option (Fin n) → Finset (E m) := fun o => o.elim VK V
  choose r a c ha hac using fun o => exists_halfSpaces_convexHull hm (Vo o)
  set A : HalfSpaces m n ((o : Option (Fin n)) × Fin (r o)) :=
    ⟨fun h => a h.1 h.2, fun h => c h.1 h.2, fun h => h.1⟩
  have hmemQ : ∀ o z, z ∈ convexHull ℝ (Vo o : Set (E m)) ↔ ∀ k, inner ℝ (a o k) z ≤ c o k :=
    fun o z => by rw [hac o]; rfl
  have hint : ∀ o z, z ∈ interior (convexHull ℝ (Vo o : Set (E m))) →
      ∀ k, inner ℝ (a o k) z < c o k := fun o z hz k => by
    rw [hac o] at hz
    exact inner_lt_of_mem_interior (ha o) hz k
  have hregion : ∀ ν y, y ∈ A.region ν ↔ y ∈ K ∧ ∀ i ∈ ν, y ∈ Q i := by
    intro ν y
    constructor
    · intro hy
      refine ⟨(hmemQ none y).mpr fun k => hy ⟨none, k⟩ fun i hi => by simp at hi,
        fun i hi => (hmemQ (some i) y).mpr fun k => hy ⟨some i, k⟩ fun j hj => ?_⟩
      rw [Option.mem_def, Option.some_inj] at hj
      exact hj ▸ hi
    · rintro ⟨hyK, hyQ⟩ ⟨o, k⟩ hrel
      cases o with
      | none => exact (hmemQ none y).mp hyK k
      | some i => exact (hmemQ (some i) y).mp (hyQ i (hrel i rfl)) k
  -- room to lower the offsets
  have hslack : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ ν, good ν → ∀ h, A.Rel ν h → inner ℝ (A.a h) (p ν) ≤ A.b h - δ) ∧
      ∀ x ∈ t, ∀ v ∈ cv x (rc x / 2), ∀ h : (o : Option (Fin n)) × Fin (r o),
        h.1 = some (ic x) → inner ℝ (A.a h) v ≤ A.b h - δ := by
    refine Filter.Eventually.and ?_ ?_
    · refine Filter.eventually_all.mpr fun ν => Filter.eventually_imp_distrib_left.mpr
        fun hν => Filter.eventually_all.mpr fun h => Filter.eventually_imp_distrib_left.mpr
        fun hrel => eventually_le_sub ?_
      obtain ⟨o, k⟩ := h
      have hpint : p ν ∈ interior (cube (p ν) (ρ ν)) :=
        mem_interior_iff_mem_nhds.mpr (cube_mem_nhds _ (hρ ν))
      cases o with
      | none => exact hint none _ (interior_mono (hcubeK ν hν) hpint) k
      | some i => exact hint (some i) _ (interior_mono (hcubeQ₁ ν hν i (hrel i rfl)) hpint) k
    · refine (Filter.eventually_all_finset t).mpr fun x hx =>
        (Filter.eventually_all_finset _).mpr fun v hv => Filter.eventually_all.mpr
        fun h => Filter.eventually_imp_distrib_left.mpr fun ho => eventually_le_sub ?_
      obtain ⟨o, k⟩ := h
      obtain rfl : o = some (ic x) := ho
      have hvc : v ∈ cube x (rc x / 2) := hmem_cube _ _ v (half_pos (hrc x)).le hv
      exact hint (some (ic x)) v
        (interior_mono (hcubeQ₂ x hx) (cube_half_subset_interior (hrc x) hvc)) k
  obtain ⟨δ, ⟨hδ₁, hδ₂⟩, hδ⟩ := (hslack.and self_mem_nhdsWithin).exists
  obtain ⟨b', hb', hGP⟩ := A.exists_offsets_gp (show (0 : ℝ) < δ from hδ)
  set A' := A.withOffsets b'
  have hsub : ∀ ν, A'.region ν ⊆ A.region ν := fun ν y hy h hh => (hy h hh).trans (hb' h).2
  have hlow : ∀ h y, inner ℝ (A.a h) y ≤ A.b h - δ → inner ℝ (A'.a h) y ≤ A'.b h :=
    fun h y hy => hy.trans (hb' h).1.le
  have hmemA' : ∀ ν, good ν → p ν ∈ A'.region ν := fun ν hν h hh => hlow h _ (hδ₁ ν hν h hh)
  have hnerve : A'.nerve = nerveSets W := by
    refine SetLike.ext fun ν => ?_
    change ν.Nonempty ∧ (A'.region ν).Nonempty ↔ ν.Nonempty ∧ (⋂ i ∈ ν, W i).Nonempty
    refine ⟨fun ⟨hν, y, hy⟩ => ⟨hν, y, ?_⟩, fun hν => ⟨hν.1, p ν, hmemA' ν hν⟩⟩
    have := (hregion ν y).mp (hsub ν hy)
    exact Set.mem_iInter₂.mpr fun i hi => hQW i (this.2 i hi)
  have hbdd : Bornology.IsBounded (A'.region ∅) :=
    hKc.isBounded.subset fun y hy => ((hregion ∅ y).mp (hsub ∅ hy)).1
  have hcov : ∀ y ∈ A'.region ∅, ∃ i, y ∈ A'.region {i} := by
    intro y hy
    have hyK := ((hregion ∅ y).mp (hsub ∅ hy)).1
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (hcover hyK)
    refine ⟨ic x, fun h hh => ?_⟩
    obtain ⟨o, k⟩ := h
    cases o with
    | none => exact hy ⟨none, k⟩ fun i hi => by cases hi
    | some i =>
      obtain rfl : i = ic x := Finset.mem_singleton.mp (hh i rfl)
      apply hlow
      rw [← hcv x _ (half_pos (hrc x)).le] at hyx
      exact inner_le_of_mem_convexHull (fun v hv => hδ₂ x hx v hv ⟨some (ic x), k⟩ rfl) hyx
  have hgood₀ : good {i₀} :=
    ⟨Finset.singleton_nonempty i₀, x₀, Set.mem_iInter₂.mpr fun i hi => by
      rwa [Finset.mem_singleton.mp hi]⟩
  have hne' : (A'.region ∅).Nonempty :=
    ⟨p {i₀}, HalfSpaces.region_subset_region_empty _ (hmemA' {i₀} hgood₀)⟩
  rw [← hnerve]
  exact HalfSpaces.paperCollapsible_nerve hGP hbdd hcov hne'

/-- **Lemma 5.9.** If `W_1, …, W_n ⊆ ℝ^m` are open and convex and their union is convex and
nonempty, their nerve collapses to a point. -/
theorem lemma_5_9 {m n : ℕ} (W : Fin n → Set (E m)) (hopen : ∀ i, IsOpen (W i))
    (hconv : ∀ i, Convex ℝ (W i)) (hU : Convex ℝ (⋃ i, W i)) (hne : (⋃ i, W i).Nonempty) :
    PaperCollapsible (nerveSets W) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact lemma_5_9_zero W hne
  · exact lemma_5_9_of_pos hm W hopen hconv hU hne

/-- **Lemma 5.9**, with collapsibility through free pairs of codimension one. -/
theorem lemma_5_9_collapsible {m n : ℕ} (W : Fin n → Set (E m)) (hopen : ∀ i, IsOpen (W i))
    (hconv : ∀ i, Convex ℝ (W i)) (hU : Convex ℝ (⋃ i, W i)) (hne : (⋃ i, W i).Nonempty) :
    Collapsible (nerveSets W) :=
  (proposition_B_2 _).mp (lemma_5_9 W hopen hconv hU hne)

end NeuralCodes
