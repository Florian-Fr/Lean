module

public import TopologicalFLM.ProjectiveUpper
public import TopologicalFLM.PolytopeFLM
public import TopologicalFLM.QuotientConverse

/-! The polytope (12) from the proof of Lemma 17,
P = conv{±1_A/(|A|+1) : A ∈ F}, for a weakly exchanging family F. Facets through a vertex and
through its antipode are disjoint ((13)–(15)), so its gauge norm contains no isometric ℓ₁².
With the cograph families of Theorem 5 this gives the lower half of the Θ(log² N) statement in
the introduction: some quotient of ℓ₁^N of dimension of order log² N has no isometric ℓ₁². -/

@[expose] public section
noncomputable section
open Set Topology Finset
namespace TopologicalFLM
open TopComb

namespace Exchange
open Ball Signed Module Metric
open scoped Pointwise
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Coordinates satisfying the inequalities (13) on the members of the family. -/
def Bounded (F : Family α) (x : α → ℝ) := ∀ C ∈ F.sets, ∑ i ∈ C, x i ≤ C.card + 1

omit [Fintype α] in
/-- If x(A) = |A|+1, then x_i ≥ 1 on A, by downward closure. -/
theorem coord_ge_one {F : Family α} {x : α → ℝ} (hx : Bounded F x) {A : Finset α}
    (hA : A ∈ F.sets) (h : ∑ i ∈ A, x i = A.card + 1) {i : α} (hi : i ∈ A) : 1 ≤ x i := by
  have hsplit := Finset.add_sum_erase A x hi
  have hc := Finset.card_erase_of_mem hi
  have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨i, hi⟩
  rcases (A.erase i).eq_empty_or_nonempty with he|hne
  · rw [he, Finset.sum_empty, add_zero] at hsplit
    have h1 : A.card = 1 := by rw [he, Finset.card_empty] at hc; omega
    rw [h1] at h
    push_cast at h
    linarith
  · have hb := hx _ (F.sub A hA _ (Finset.erase_subset i A) hne)
    rw [hc, Nat.cast_sub hpos] at hb
    push_cast at hb
    linarith

omit [Fintype α] in
/-- (15): two members exposed with the same sign intersect, by weak exchange. -/
theorem coord_meet {F : Family α} {x : α → ℝ} (hx : Bounded F x) {A B : Finset α}
    (hA : A ∈ F.sets) (hB : B ∈ F.sets) (ha : ∑ i ∈ A, x i = A.card + 1)
    (hb : ∑ i ∈ B, x i = B.card + 1) : ¬ Disjoint A B := by
  intro hd
  let y : α → ℝ := fun i => x i - 1
  have ysum (C : Finset α) : ∑ i ∈ C, y i = ∑ i ∈ C, x i - C.card := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hy (C : Finset α) (hC : C ∈ F.sets) : ∑ i ∈ C, y i ≤ 1 := by
    have := hx C hC; rw [ysum]; linarith
  have hyA : ∑ i ∈ A, y i = 1 := by rw [ysum]; linarith
  have hyB : ∑ i ∈ B, y i = 1 := by rw [ysum]; linarith
  have nn {C : Finset α} (hC : C ∈ F.sets) (hc : ∑ i ∈ C, x i = C.card + 1) (i : α) (hi : i ∈ C) :
      0 ≤ y i := by
    have := coord_ge_one hx hC hc hi; simp only [y]; linarith
  have pos {C : Finset α} (hC : C ∈ F.sets) (hc : ∑ i ∈ C, x i = C.card + 1)
      (hyC : ∑ i ∈ C, y i = 1) :
      C.filter (fun i => 0 < y i) ∈ F.sets ∧ ∑ i ∈ C.filter (fun i => 0 < y i), y i = 1 := by
    have hs : ∑ i ∈ C.filter (fun i => 0 < y i), y i = 1 := by
      rw [Finset.sum_filter_of_ne fun i hi hne => lt_of_le_of_ne (nn hC hc i hi) (Ne.symm hne)]
      exact hyC
    refine ⟨F.sub C hC _ (Finset.filter_subset _ _) ?_, hs⟩
    exact Finset.nonempty_of_sum_ne_zero (by rw [hs]; norm_num)
  obtain ⟨hA', sA⟩ := pos hA ha hyA
  obtain ⟨hB', sB⟩ := pos hB hb hyB
  have hd' := Finset.disjoint_filter_filter (p := fun i => 0 < y i) (q := fun i => 0 < y i) hd
  have grow {S T : Finset α} (hS : ∑ i ∈ S, y i = 1) (hdST : Disjoint S T)
      (hT : ∀ i ∈ T, 0 < y i) {i : α} (hi : i ∈ T) (hins : insert i S ∈ F.sets) : False := by
    have hni : i ∉ S := Finset.disjoint_right.mp hdST hi
    have := hy _ hins
    rw [Finset.sum_insert hni, hS] at this
    linarith [hT i hi]
  rcases F.exchange _ hA' _ hB' hd' with ⟨i, hi, hins⟩|⟨i, hi, hins⟩
  · exact grow sA hd' (fun j hj => (Finset.mem_filter.mp hj).2) hi hins
  · exact grow sB hd'.symm (fun j hj => (Finset.mem_filter.mp hj).2) hi hins

/-- The vertex 1_A/(|A|+1) of the polytope (12). -/
def point (A : Finset α) : α → ℝ := fun i => if i ∈ A then ((A.card : ℝ) + 1)⁻¹ else 0

/-- The positive vertices of the polytope (12), indexed by the members of the family. -/
def gen (F : Family α) : ↥F.sets → (α → ℝ) := fun A => point A.val

/-- The polytope (12). -/
def polytope (F : Family α) : Set (α → ℝ) := convexHull ℝ (range (signed (gen F)))

/-- The coordinates of a linear functional. -/
def coord (g : (α → ℝ) →ₗ[ℝ] ℝ) (i : α) : ℝ := g fun j => if i = j then 1 else 0

theorem apply_point (g : (α → ℝ) →ₗ[ℝ] ℝ) (A : Finset α) :
    g (point A) = (∑ i ∈ A, coord g i) / ((A.card : ℝ) + 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [point, coord, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
    ← Finset.mul_sum]
  rw [div_eq_inv_mul]

/-- The face rule (14)–(15): two vertices on a common exposed face have intersecting supports
when they have the same sign, and disjoint supports when they have opposite signs. -/
theorem face_rule {F : Family α} (g : (α → ℝ) →ₗ[ℝ] ℝ) (hg : ∀ l, g (signed (gen F) l) ≤ 1)
    {l m : Label ↥F.sets} (hl : g (signed (gen F) l) = 1) (hm : g (signed (gen F) m) = 1) :
    (l.isLeft = m.isLeft → ¬ Disjoint (base l).val (base m).val) ∧
      (l.isLeft ≠ m.isLeft → Disjoint (base l).val (base m).val) := by
  let x := coord g
  have pos (A : ↥F.sets) : g (signed (gen F) (.inl A)) = (∑ i ∈ A.val, x i) / ((A.val.card : ℝ) + 1) :=
    apply_point g A.val
  have neg (A : ↥F.sets) :
      g (signed (gen F) (.inr A)) = (∑ i ∈ A.val, -x i) / ((A.val.card : ℝ) + 1) := by
    change g (-point A.val) = _
    rw [map_neg, apply_point, Finset.sum_neg_distrib, neg_div]
  have cpos (A : ↥F.sets) : (0 : ℝ) < (A.val.card : ℝ) + 1 := by positivity
  have hx : Bounded F x := fun C hC => by
    have := hg (.inl ⟨C, hC⟩)
    rw [pos, div_le_one (cpos ⟨C, hC⟩)] at this
    exact this
  have hx' : Bounded F (fun i => -x i) := fun C hC => by
    have := hg (.inr ⟨C, hC⟩)
    rw [neg, div_le_one (cpos ⟨C, hC⟩)] at this
    exact this
  rcases l with A|A <;> rcases m with B|B
  · rw [pos, div_eq_one_iff_eq (cpos A).ne'] at hl
    rw [pos, div_eq_one_iff_eq (cpos B).ne'] at hm
    exact ⟨fun _ => coord_meet hx A.2 B.2 hl hm, fun h => absurd rfl h⟩
  · rw [pos, div_eq_one_iff_eq (cpos A).ne'] at hl
    rw [neg, div_eq_one_iff_eq (cpos B).ne'] at hm
    refine ⟨fun h => absurd h (by simp), fun _ => Finset.disjoint_left.mpr fun i hiA hiB => ?_⟩
    have h1 : 1 ≤ x i := coord_ge_one hx A.2 hl hiA
    have h2 : 1 ≤ -x i := coord_ge_one hx' B.2 hm hiB
    linarith
  · rw [neg, div_eq_one_iff_eq (cpos A).ne'] at hl
    rw [pos, div_eq_one_iff_eq (cpos B).ne'] at hm
    refine ⟨fun h => absurd h (by simp), fun _ => Finset.disjoint_left.mpr fun i hiA hiB => ?_⟩
    have h1 : 1 ≤ -x i := coord_ge_one hx' A.2 hl hiA
    have h2 : 1 ≤ x i := coord_ge_one hx B.2 hm hiB
    linarith
  · rw [neg, div_eq_one_iff_eq (cpos A).ne'] at hl
    rw [neg, div_eq_one_iff_eq (cpos B).ne'] at hm
    exact ⟨fun _ => coord_meet hx' A.2 B.2 hl hm, fun h => absurd rfl h⟩

theorem polytope_symm (F : Family α) (x : α → ℝ) (hx : x ∈ polytope F) : -x ∈ polytope F := by
  have hS : -range (signed (gen F)) = range (signed (gen F)) := by
    ext y
    simp only [Set.mem_neg, Set.mem_range]
    constructor
    · rintro ⟨l, hl⟩
      exact ⟨Signed.flip _ l, by rw [signed_flip, hl, neg_neg]⟩
    · rintro ⟨l, rfl⟩
      exact ⟨Signed.flip _ l, by rw [signed_flip]⟩
  have : -x ∈ -polytope F := by simpa using hx
  rwa [polytope, ← convexHull_neg, hS] at this

theorem zero_mem_interior [Nonempty α] (F : Family α) : (0 : α → ℝ) ∈ interior (polytope F) := by
  let n := Fintype.card α
  have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  let r : ℝ := 1 / (2 * n)
  have hr : 0 < r := by positivity
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) fun z hz => ?_
  have hz' (i : α) : |z i| < r := by
    have := (pi_norm_lt_iff hr).mp (mem_ball_zero_iff.mp hz) i
    simpa using this
  have hconv : Convex ℝ (polytope F) := convex_convexHull ℝ _
  have hp (i : α) : point ({i} : Finset α) ∈ polytope F :=
    subset_convexHull ℝ _ ⟨.inl ⟨{i}, F.atom i⟩, rfl⟩
  have hm (i : α) : -point ({i} : Finset α) ∈ polytope F :=
    subset_convexHull ℝ _ ⟨.inr ⟨{i}, F.atom i⟩, rfl⟩
  obtain ⟨i0⟩ := ‹Nonempty α›
  have h0 : (0 : α → ℝ) ∈ polytope F := by
    have := hconv (hp i0) (hm i0) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)
    rwa [smul_neg, add_neg_cancel] at this
  let q (i : α) : α → ℝ := if 0 ≤ z i then point {i} else -point {i}
  have hq (i : α) : q i ∈ polytope F := by
    simp only [q]; split_ifs
    · exact hp i
    · exact hm i
  let W : Option α → ℝ := fun o => o.elim (1 - ∑ i, 2*|z i|) (fun i => 2*|z i|)
  let Z : Option α → (α → ℝ) := fun o => o.elim 0 q
  have hsum : ∑ i, 2*|z i| ≤ 1 := by
    calc ∑ i, 2*|z i| ≤ ∑ _i : α, 2*r := Finset.sum_le_sum fun i _ => by linarith [hz' i]
      _ = 1 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, r, n]; field_simp
  have key := hconv.sum_mem (t := Finset.univ) (w := W) (z := Z)
    (fun o _ => by cases o <;> simp only [W, Option.elim] <;> first | linarith | positivity)
    (by rw [Fintype.sum_option]; simp only [W, Option.elim]; ring)
    (fun o _ => by cases o; exacts [h0, hq _])
  convert key using 1
  rw [Fintype.sum_option]
  simp only [W, Z, Option.elim, smul_zero, zero_add]
  have ps (j : α) : point ({j} : Finset α) j = 1/2 := by
    simp only [point, Finset.mem_singleton, Finset.card_singleton, ite_true]
    norm_num
  have ps' (b j : α) (h : b ≠ j) : point ({b} : Finset α) j = 0 := by
    simp only [point, Finset.mem_singleton, Ne.symm h, ite_false]
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp only [q]
    split_ifs with h
    · rw [abs_of_nonneg h, ps]; ring
    · rw [Pi.neg_apply, abs_of_neg (lt_of_not_ge h), ps]; ring
  · intro b _ hb
    simp only [q]
    split_ifs
    · rw [ps' b j hb, mul_zero]
    · rw [Pi.neg_apply, ps' b j hb, neg_zero, mul_zero]
  · simp

/-- The polytope (12) as a symmetric convex body. -/
def body [Nonempty α] (F : Family α) : Body (α → ℝ) :=
  ⟨polytope F, (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ), convex_convexHull ℝ _,
    polytope_symm F, zero_mem_interior F⟩

/-- The gauge norm of the polytope (12) contains no isometric ℓ₁². -/
theorem no_pair [Nonempty α] (F : Family α) (x y : (body F).Space) : ¬ PairOne x y := by
  intro hxy
  let B := body F
  have hverts : ballVertices B.Space ⊆ range (signed (gen F)) := by
    rw [B.ballVertices_eq]
    exact extremePoints_convexHull_subset (E := α → ℝ)
  have hfin : (ballVertices B.Space).Finite := (Set.finite_range _).subset hverts
  have hl : LOne ![x, y] := fun a => by simpa [Fin.sum_univ_two] using hxy (a 0) (a 1)
  obtain ⟨w, hw, hlw⟩ := lone_vertices hfin hl
  obtain ⟨l0, h0⟩ := hverts (hw 0)
  obtain ⟨l1, h1⟩ := hverts (hw 1)
  have hp (a b : ℝ) : ‖a • w 0 + b • w 1‖ = |a| + |b| := by
    simpa [Fin.sum_univ_two] using hlw ![a, b]
  have unit (j : Fin 2) : ‖w j‖ = 1 := hlw.unit j
  have inball (l : Label ↥F.sets) : ‖(signed (gen F) l : B.Space)‖ ≤ 1 := by
    have : (signed (gen F) l : B.Space) ∈ closedBall (0 : B.Space) 1 := by
      rw [B.closedBall_eq]
      exact (subset_convexHull ℝ (range (signed (gen F))) (mem_range_self l) :
        signed (gen F) l ∈ polytope F)
    simpa using this
  have bound (g : StrongDual ℝ B.Space) (hg : ‖g‖ ≤ 1) (v : B.Space) (hv : ‖v‖ ≤ 1) : g v ≤ 1 :=
    (le_abs_self _).trans ((g.le_opNorm v).trans (by nlinarith [norm_nonneg g, norm_nonneg v]))
  -- A norming functional at w₀ + w₁.
  obtain ⟨g, hg, hgs⟩ := exists_dual_vector'' ℝ (w 0 + w 1)
  have hs : ‖w 0 + w 1‖ = 2 := by
    have := hp 1 1
    simp only [one_smul, abs_one] at this
    rw [this]; norm_num
  rw [hs, map_add] at hgs
  have g0 : g (w 0) = 1 := by
    have := bound g hg _ (unit 0).le; have := bound g hg _ (unit 1).le; push_cast at hgs; linarith
  have g1 : g (w 1) = 1 := by
    have := bound g hg _ (unit 0).le; have := bound g hg _ (unit 1).le; push_cast at hgs; linarith
  -- A norming functional at w₀ - w₁.
  obtain ⟨h, hh, hhs⟩ := exists_dual_vector'' ℝ (w 0 - w 1)
  have hd : ‖w 0 - w 1‖ = 2 := by
    have := hp 1 (-1)
    simp only [one_smul, neg_one_smul, abs_one, abs_neg, ← sub_eq_add_neg] at this
    rw [this]; norm_num
  rw [hd, map_sub] at hhs
  have hneg : ‖-w 1‖ ≤ 1 := by rw [norm_neg, unit 1]
  have h0' : h (w 0) = 1 := by
    have := bound h hh _ (unit 0).le; have := bound h hh _ hneg
    rw [map_neg] at this; push_cast at hhs; linarith
  have h1' : h (-w 1) = 1 := by
    have := bound h hh _ (unit 0).le; have := bound h hh _ hneg
    rw [map_neg] at this ⊢; push_cast at hhs; linarith
  have all (k : StrongDual ℝ B.Space) (hk : ‖k‖ ≤ 1) (l : Label ↥F.sets) :
      (k.toLinearMap : (α → ℝ) →ₗ[ℝ] ℝ) (signed (gen F) l) ≤ 1 :=
    bound k hk _ (inball l)
  have rg := face_rule (F := F) g.toLinearMap (all g hg)
    (l := l0) (m := l1) (by have := g0; rw [← h0] at this; exact this)
    (by have := g1; rw [← h1] at this; exact this)
  have rh := face_rule (F := F) h.toLinearMap (all h hh) (l := l0) (m := Signed.flip _ l1)
    (by have := h0'; rw [← h0] at this; exact this)
    (by
      have e : (signed (gen F) (Signed.flip _ l1) : B.Space) = -w 1 := by
        rw [← h1]; exact signed_flip (gen F) l1
      exact (congrArg h e).trans h1')
  have hb : base (Signed.flip _ l1) = base l1 := by cases l1 <;> rfl
  have hf : (Signed.flip _ l1).isLeft = !l1.isLeft := by cases l1 <;> rfl
  rw [hb, hf] at rh
  by_cases e : l0.isLeft = l1.isLeft
  · exact rg.1 e (rh.2 (by rw [e]; cases l1.isLeft <;> simp))
  · exact rh.1 (by cases h' : l0.isLeft <;> cases h'' : l1.isLeft <;> simp_all) (rg.2 e)

end Exchange

namespace Ball
open Module Metric

theorem no_pair_of_subsingleton {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Subsingleton X] (x y : X) : ¬ PairOne x y := by
  intro h
  have := h 1 0
  rw [Subsingleton.elim (1 • x + 0 • y) 0, norm_zero] at this
  norm_num at this

/-- The introduction: the largest dimension of a quotient of ℓ₁^N containing no isometric
ℓ₁² is Θ(log² N). The lower bound uses the polytope (12) for the cograph families of
Theorem 5; the upper bound is Theorem 36 (`quotient_no_pair`). -/
theorem no_pair_theta (N : ℕ) :
    (∃ S : Submodule ℝ (L1 N), (∀ x y : L1 N ⧸ S, ¬ PairOne x y) ∧
        Real.log N ^ 2 / (100 * Real.log 2 ^ 2) - 1 ≤ finrank ℝ (L1 N ⧸ S)) ∧
    ∀ S : Submodule ℝ (L1 N), (∀ x y : L1 N ⧸ S, ¬ PairOne x y) →
        (finrank ℝ (L1 N ⧸ S) : ℝ) ≤ 4 * Real.log (2 * N) ^ 2 + 1 := by
  constructor
  · let t : ℝ := Real.logb 2 N / 10
    have ht : 0 ≤ t := by
      refine div_nonneg ?_ (by norm_num)
      rcases Nat.eq_zero_or_pos N with h|h
      · simp [h]
      · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
    let n := ⌊t ^ 2⌋₊
    have hlt : t ^ 2 - 1 < n := by have := Nat.lt_floor_add_one (t ^ 2); linarith
    have ht2 : Real.log N ^ 2 / (100 * Real.log 2 ^ 2) = t ^ 2 := by
      simp only [t, Real.logb]; ring
    rw [ht2]
    suffices ∃ S : Submodule ℝ (L1 N), (∀ x y : L1 N ⧸ S, ¬ PairOne x y) ∧
        finrank ℝ (L1 N ⧸ S) = n by
      obtain ⟨S, hS, hd⟩ := this
      exact ⟨S, hS, by rw [hd]; exact hlt.le⟩
    rcases Nat.eq_zero_or_pos n with hn|hn
    · refine ⟨⊤, fun x y => no_pair_of_subsingleton x y, ?_⟩
      rw [hn]
      exact finrank_zero_of_subsingleton
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨F, hF⟩ := Exchange.small (α := Fin n)
    let B := Exchange.body F
    let m := F.sets.card
    -- The number of antipodal vertex pairs is at most N.
    have hmN : m ≤ N := by
      have hN : (0 : ℝ) < N := by
        by_contra hN
        have : (N : ℝ) = 0 := le_antisymm (not_lt.mp hN) (Nat.cast_nonneg N)
        have : t = 0 := by simp [t, this]
        have : n = 0 := by simp [n, this]
        omega
      have hsq : Real.sqrt n ≤ t := by
        rw [Real.sqrt_le_left ht]
        exact Nat.floor_le (sq_nonneg t)
      have : (m : ℝ) ≤ N := by
        refine hF.trans ?_
        rw [Fintype.card_fin]
        calc (2 : ℝ) ^ (10 * Real.sqrt n) ≤ 2 ^ (Real.logb 2 N) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp only [t] at hsq; linarith)
          _ = N := Real.rpow_logb (by norm_num) (by norm_num) hN
      exact_mod_cast this
    let e := F.sets.equivFin
    let v : Fin m → B.Space := fun k => Exchange.gen F (e.symm k)
    have hrange : range (signed v) = range (signed (Exchange.gen F)) := by
      ext z
      constructor
      · rintro ⟨(k|k), rfl⟩
        · exact ⟨.inl (e.symm k), rfl⟩
        · exact ⟨.inr (e.symm k), rfl⟩
      · rintro ⟨(A|A), rfl⟩
        · exact ⟨.inl (e A), show Exchange.gen F (e.symm (e A)) = _ by rw [Equiv.symm_apply_apply]; rfl⟩
        · exact ⟨.inr (e A), show -Exchange.gen F (e.symm (e A)) = _ by rw [Equiv.symm_apply_apply]; rfl⟩
    have hball : PolyBall v := by
      unfold PolyBall
      rw [B.closedBall_eq, hrange]
      rfl
    obtain ⟨hQ, -⟩ := polyBall_quotNorm v hball hmN
    let Q := combination (Ball.pad v N)
    let iso := kerIsometry Q hQ
    refine ⟨LinearMap.ker Q, fun x y hxy => ?_, ?_⟩
    · exact Exchange.no_pair F (iso x) (iso y) ((pairOne_iff_of_isometry iso x y).mpr hxy)
    · rw [iso.toLinearEquiv.finrank_eq]
      exact Module.finrank_fin_fun ℝ
  · intro S hS
    rcases Nat.eq_zero_or_pos (finrank ℝ (L1 N ⧸ S)) with h0|h0
    · rw [h0, Nat.cast_zero]; positivity
    obtain ⟨d, hd⟩ : ∃ d, finrank ℝ (L1 N ⧸ S) = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
    have := quotient_no_pair S hd hS
    rw [hd]; push_cast; linarith

end Ball

end TopologicalFLM
