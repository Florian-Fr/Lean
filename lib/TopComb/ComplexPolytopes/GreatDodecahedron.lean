module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import TopComb.CohenMacaulay.TopHomology
public import TopComb.ComplexPolytopes.GradedFamilies
public import TopComb.ComplexPolytopes.GreatDodecahedronFaces
public import TopComb.FaceNumbers.CohenMacaulay

/-!
# The great dodecahedron as a regular complex polytope

Let `v_0, …, v_11` be the vertices of an icosahedron in `ℝ^3 ⊆ ℂ^3`, the cyclic permutations of
`(0, ±1, ±φ)` with the golden ratio `φ`. The great dodecahedron `{5, 5/2}` has the vertices and the
edges of the icosahedron, and its faces lie in the 12 planes `⟨v_c, x⟩ = φ`. The complex affine
subspaces spanned by its faces form a regular complex polytope. Its flag complex is a triangulation
of a closed surface with Euler characteristic `-6`, so it is not Cohen–Macaulay.

* `TopComb.ComplexPolytopes.greatDodecahedron`: the family of the affine subspaces.
* `TopComb.ComplexPolytopes.isRegularComplexPolytope_greatDodecahedron`: **it is a regular complex
  polytope**.
* `TopComb.ComplexPolytopes.not_isCohenMacaulay_greatDodecahedron`: **the flag complex is not
  Cohen–Macaulay over any nontrivial commutative ring**.
* `TopComb.ComplexPolytopes.GreatDodecahedron.two_le_norm_sub`,
  `TopComb.ComplexPolytopes.GreatDodecahedron.norm_sub_eq_two_iff`: two vertices have minimal
  distance if and only if they are joined by an edge.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex
  TauCeti.PreAbstractSimplicialComplex

open scoped goldenRatio InnerProductSpace

namespace TopComb.ComplexPolytopes

namespace GreatDodecahedron

open Face

/-! ### Coordinates in `ℤ[φ]` -/

/-- The number `a + b φ`. -/
noncomputable def value (x : ℤ × ℤ) : ℂ := x.1 + x.2 * (φ : ℝ)

/-- The product `(a + b φ) (c + d φ)`. -/
def mulPair (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

theorem phi_mul_phi : ((φ : ℝ) : ℂ) * (φ : ℝ) = (φ : ℝ) + 1 := by
  rw [← sq]
  exact_mod_cast Real.goldenRatio_sq

theorem value_mulPair (x y : ℤ × ℤ) : value (mulPair x y) = value x * value y := by
  have h := phi_mul_phi
  simp only [value, mulPair]
  generalize ((φ : ℝ) : ℂ) = t at h ⊢
  push_cast
  linear_combination (-(x.2 * y.2 : ℂ)) * h

theorem value_add (x y : ℤ × ℤ) : value (x + y) = value x + value y := by
  simp only [value, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem value_sub (x y : ℤ × ℤ) : value (x - y) = value x - value y := by
  simp only [value, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

theorem conj_value (x : ℤ × ℤ) : starRingEnd ℂ (value x) = value x := by
  simp only [value, map_add, map_mul, map_intCast, Complex.conj_ofReal]

/-- The coordinates of the vertices in `ℤ[φ]`. -/
def coord (a : Fin 12) (i : Fin 3) : ℤ × ℤ :=
  (([[(0, 0), (1, 0), (0, 1)], [(0, 0), (1, 0), (0, -1)], [(0, 0), (-1, 0), (0, 1)],
    [(0, 0), (-1, 0), (0, -1)], [(0, 1), (0, 0), (1, 0)], [(0, -1), (0, 0), (1, 0)],
    [(0, 1), (0, 0), (-1, 0)], [(0, -1), (0, 0), (-1, 0)], [(1, 0), (0, 1), (0, 0)],
    [(1, 0), (0, -1), (0, 0)], [(-1, 0), (0, 1), (0, 0)], [(-1, 0), (0, -1), (0, 0)]] :
      List (List (ℤ × ℤ))).getD a []).getD i (0, 0)

/-- The inner products of the vertices. -/
def gram (a b : Fin 12) : ℤ × ℤ :=
  mulPair (coord a 0) (coord b 0) + mulPair (coord a 1) (coord b 1) +
    mulPair (coord a 2) (coord b 2)

/-- **The vertices of the icosahedron** in `ℂ^3`. -/
noncomputable def point (a : Fin 12) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i => value (coord a i)

theorem inner_point (a b : Fin 12) : ⟪point a, point b⟫_ℂ = value (gram a b) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, gram, value_add, value_add, value_mulPair,
    value_mulPair, value_mulPair]
  simp only [point, RCLike.inner_apply, conj_value]
  ring

theorem value_one : value (0, 1) = (φ : ℝ) := by simp [value]

/-- The vertices of the pentagon with the center `c` are the vertices in the plane
`⟨v_c, x⟩ = φ`. -/
theorem value_gram_eq_iff (c a : Fin 12) :
    value (gram c a) = (φ : ℝ) ↔ vertex a ≤ pentagon c := by
  have h : ∀ c a, vertex a ≤ pentagon c ∧ gram c a = (0, 1) ∨ ¬ vertex a ≤ pentagon c ∧
      (gram c a = (2, 1) ∨ gram c a = (-2, -1) ∨ gram c a = (0, -1)) := by decide +kernel
  have hφ := Real.goldenRatio_pos
  rcases h c a with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact iff_of_true (by rw [h₂, value_one]) h₁
  · refine iff_of_false (fun h => ?_) h₁
    have h' : ((gram c a).1 : ℝ) + (gram c a).2 * φ = φ := by
      unfold value at h
      exact_mod_cast h
    rcases h₂ with h₂ | h₂ | h₂ <;> rw [h₂] at h' <;> norm_num at h' <;> linarith

/-! ### The family of the affine subspaces -/

/-- **The subspace of a face**: the points `p` with `⟨v_c, p⟩ = φ` for the centers `c` of the
pentagons that contain the face. -/
noncomputable def span (x : Face) : AffineSubspace ℂ (EuclideanSpace ℂ (Fin 3)) where
  carrier := {p | ∀ c, x ≤ pentagon c → ⟪point c, p⟫_ℂ = (φ : ℝ)}
  smul_vsub_vadd_mem' t p q r hp hq hr c hc := by
    rw [vsub_eq_sub, vadd_eq_add, inner_add_right, inner_smul_right, inner_sub_right, hp c hc,
      hq c hc, hr c hc, sub_self, mul_zero, zero_add]

theorem mem_span {x : Face} {p : EuclideanSpace ℂ (Fin 3)} :
    p ∈ span x ↔ ∀ c, x ≤ pentagon c → ⟪point c, p⟫_ℂ = (φ : ℝ) := Iff.rfl

theorem point_mem_span_iff (x : Face) (a : Fin 12) : point a ∈ span x ↔ vertex a ≤ x := by
  have h : ∀ (i : Fin 56) (a : Fin 12),
      (∀ c, (⟨i⟩ : Face) ≤ pentagon c → vertex a ≤ pentagon c) ↔ vertex a ≤ ⟨i⟩ := by
    decide +kernel
  rw [mem_span, ← h x.idx a]
  exact forall₂_congr fun c _ => by rw [inner_point, value_gram_eq_iff]

theorem span_le_iff (x y : Face) : span x ≤ span y ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h p hp c hc => hp c (h.trans hc)⟩
  have h' : ∀ i j : Fin 56, (∀ a, vertex a ≤ ⟨i⟩ → vertex a ≤ ⟨j⟩) → (⟨i⟩ : Face) ≤ ⟨j⟩ := by
    decide +kernel
  exact h' x.idx y.idx fun a ha =>
    (point_mem_span_iff y a).1 (h ((point_mem_span_iff x a).2 ha))

theorem span_bot : span ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun p hp => ?_
  have h₀ := hp 0 bot_le
  have h₃ := hp 3 bot_le
  have h : point 3 = -point 0 := by
    ext i
    fin_cases i <;> simp [point, coord, value]
  rw [h, inner_neg_left, h₀] at h₃
  have h' : -φ = φ := by exact_mod_cast h₃
  have := Real.goldenRatio_pos
  linarith

theorem span_top : span ⊤ = ⊤ := by
  have h : ∀ c, ¬ (⊤ : Face) ≤ pentagon c := by decide +kernel
  exact eq_top_iff.2 fun p _ c hc => (h c hc).elim

/-- The faces of the great dodecahedron, as a graded family. -/
noncomputable def family : GradedFamily Face (EuclideanSpace ℂ (Fin 3)) where
  toEmbedding := OrderEmbedding.ofMapLEIff span span_le_iff
  rank := rank
  map_bot := span_bot
  map_top := span_top
  rank_bot := rfl
  rank_top := by
    rw [finrank_euclideanSpace_fin]
    rfl
  rank_strictMono := rank_strictMono
  exists_between x y h hr := by
    obtain ⟨z, -, -, hz, -⟩ := exists_two x y h hr
    exact ⟨z, hz⟩

/-! ### The reflections -/

/-- The normal vector `v_a - v_b` of a reflection of the icosahedral group. -/
noncomputable def normal (s : Fin 15) : EuclideanSpace ℂ (Fin 3) :=
  point (mirrors.getD s (0, 0)).1 - point (mirrors.getD s (0, 0)).2

/-- The reflection in the hyperplane orthogonal to `v_a - v_b`. -/
noncomputable def reflection (s : Fin 15) :
    EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (ℂ ∙ normal s)ᗮ.reflection

theorem inner_normal (s : Fin 15) : ⟪normal s, normal s⟫_ℂ = 4 := by
  have h : ∀ s : Fin 15, gram (mirrors.getD s (0, 0)).1 (mirrors.getD s (0, 0)).1 -
      gram (mirrors.getD s (0, 0)).1 (mirrors.getD s (0, 0)).2 -
      (gram (mirrors.getD s (0, 0)).2 (mirrors.getD s (0, 0)).1 -
      gram (mirrors.getD s (0, 0)).2 (mirrors.getD s (0, 0)).2) = (4, 0) := by decide +kernel
  rw [normal, inner_sub_left, inner_sub_right, inner_sub_right, inner_point, inner_point,
    inner_point, inner_point, ← value_sub, ← value_sub, ← value_sub, h s]
  simp [value]

/-- The reflections permute the vertices. -/
theorem reflection_point (s : Fin 15) (c : Fin 12) :
    reflection s (point c) = point (perm s c) := by
  have h : ∀ (s : Fin 15) (c : Fin 12) (i : Fin 3),
      mulPair (2, 0) (coord c i) - mulPair (gram (mirrors.getD s (0, 0)).1 c -
        gram (mirrors.getD s (0, 0)).2 c) (coord (mirrors.getD s (0, 0)).1 i -
          coord (mirrors.getD s (0, 0)).2 i) = mulPair (2, 0) (coord (perm s c) i) := by
    decide +kernel
  have hn : ((‖normal s‖ : ℝ) : ℂ) ^ 2 = 4 := by
    rw [← inner_normal s, inner_self_eq_norm_sq_to_K]
    rfl
  have h₂ : value (2, 0) = 2 := by simp [value]
  rw [reflection, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  ext i
  have h' := congrArg value (h s c i)
  rw [value_sub, value_mulPair, value_mulPair, value_mulPair, value_sub, value_sub, h₂,
    ← inner_point, ← inner_point, ← inner_sub_left] at h'
  change -(2 • ((⟪normal s, point c⟫_ℂ / ((‖normal s‖ : ℝ) : ℂ) ^ 2) • normal s) - point c) i =
    value (coord (perm s c) i)
  rw [hn]
  change -(2 • ((⟪normal s, point c⟫_ℂ / 4) * normal s i) - value (coord c i)) = _
  rw [nsmul_eq_mul]
  change _ - ⟪normal s, point c⟫_ℂ * normal s i = _ at h'
  push_cast
  linear_combination h' / 2

/-- The action of a reflection on the faces is an automorphism of the poset. -/
def actIso (s : Fin 15) : Face ≃o Face where
  toFun := act s
  invFun := act s
  left_inv := act_act s
  right_inv := act_act s
  map_rel_iff' {x y} := by
    have h : ∀ i j : Fin 56, (∀ c, (⟨j⟩ : Face) ≤ pentagon c → (⟨i⟩ : Face) ≤ pentagon c) →
        (⟨i⟩ : Face) ≤ ⟨j⟩ := by decide +kernel
    have key (x y : Face) (hxy : x ≤ y) : act s x ≤ act s y := by
      refine h _ _ fun c hc => ?_
      rw [← perm_perm s c] at hc ⊢
      exact (act_le_pentagon_iff s x _).2 (hxy.trans ((act_le_pentagon_iff s y _).1 hc))
    refine ⟨fun hxy => ?_, key x y⟩
    rw [← act_act s x, ← act_act s y]
    exact key _ _ hxy

/-- The automorphisms of the poset that are induced by unitary affine maps. -/
def IsRealized (e : Face ≃o Face) : Prop :=
  ∃ g : EuclideanSpace ℂ (Fin 3) ≃ᵃⁱ[ℂ] EuclideanSpace ℂ (Fin 3), ∀ x p,
    p ∈ span x ↔ g p ∈ span (e x)

theorem isRealized_refl : IsRealized (OrderIso.refl _) := ⟨.refl ℂ _, fun _ _ => Iff.rfl⟩

theorem IsRealized.trans {e e' : Face ≃o Face} (h : IsRealized e) (h' : IsRealized e') :
    IsRealized (e.trans e') := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  exact ⟨g.trans g', fun x p => (hg x p).trans (hg' _ _)⟩

theorem isRealized_actIso (s : Fin 15) : IsRealized (actIso s) := by
  refine ⟨(reflection s).toAffineIsometryEquiv, fun x p => ?_⟩
  have h (c : Fin 12) : ⟪point (perm s c), reflection s p⟫_ℂ = ⟪point c, p⟫_ℂ := by
    rw [← reflection_point, LinearIsometryEquiv.inner_map_map]
  change _ ↔ reflection s p ∈ span (act s x)
  rw [mem_span, mem_span]
  constructor
  · intro hp c hc
    rw [← perm_perm s c] at hc ⊢
    rw [h]
    exact hp _ ((act_le_pentagon_iff s x _).1 hc)
  · intro hp c hc
    rw [← h]
    exact hp _ ((act_le_pentagon_iff s x _).2 hc)

theorem IsRealized.symm {e : Face ≃o Face} (h : IsRealized e) : IsRealized e.symm := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g.symm, fun x p => ?_⟩
  rw [hg (e.symm x), e.apply_symm_apply, g.apply_symm_apply]

theorem rank_actIso (s : Fin 15) (x : Face) : rank (actIso s x) = rank x := by
  have h : ∀ (s : Fin 15) (i : Fin 56), rank (act s ⟨i⟩) = rank ⟨i⟩ := by decide +kernel
  exact h s x.idx

/-- **The realized automorphisms are transitive on the flags.** -/
theorem exists_isRealized {x y z : Face} (hx : rank x = 1) (hy : rank y = 2) (hz : rank z = 3)
    (hxy : x < y) (hyz : y < z) :
    ∃ e, IsRealized e ∧ e x = ⟨1⟩ ∧ e y = ⟨13⟩ ∧ e z = ⟨47⟩ := by
  obtain ⟨s, t, h₁⟩ := exists_act_vertex x hx
  have hy₁ : rank (actIso s (actIso t y)) = 2 := by rw [rank_actIso, rank_actIso, hy]
  have hz₁ : rank (actIso s (actIso t z)) = 3 := by rw [rank_actIso, rank_actIso, hz]
  have hxy₁ : ⟨1⟩ < actIso s (actIso t y) := by
    rw [← h₁]
    exact (actIso s).strictMono ((actIso t).strictMono hxy)
  obtain ⟨u, h₂, h₃⟩ := exists_act_edge _ hy₁ hxy₁
  have hz₂ : rank (actIso u (actIso s (actIso t z))) = 3 := by rw [rank_actIso, hz₁]
  have hyz₂ : ⟨13⟩ < actIso u (actIso s (actIso t z)) := by
    rw [← h₃]
    exact (actIso u).strictMono ((actIso s).strictMono ((actIso t).strictMono hyz))
  have hr := ((isRealized_actIso t).trans (isRealized_actIso s)).trans (isRealized_actIso u)
  have hx₃ : actIso u (actIso s (actIso t x)) = ⟨1⟩ := (congrArg (act u) h₁).trans h₂
  rcases exists_act_pentagon _ hz₂ hyz₂ with h | ⟨w, h₄, h₅, h₆⟩
  · exact ⟨_, hr, hx₃, h₃, h⟩
  · exact ⟨_, hr.trans (isRealized_actIso w), (congrArg (act w) hx₃).trans h₄,
      (congrArg (act w) h₃).trans h₅, h₆⟩

/-! ### Distances of the vertices -/

theorem norm_sub_sq (a b : Fin 12) :
    ‖point a - point b‖ ^ 2 = 2 * (2 + φ) - 2 * ((gram a b).1 + (gram a b).2 * φ) := by
  have h₁ : ∀ a, gram a a = (2, 1) := by decide +kernel
  have h₂ : ∀ a b, gram b a = gram a b := by decide +kernel
  have h : ((‖point a - point b‖ ^ 2 : ℝ) : ℂ) = ⟪point a - point b, point a - point b⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_point, inner_point, inner_point,
    inner_point, h₁, h₁, h₂ a b] at h
  have h' : ((‖point a - point b‖ ^ 2 : ℝ) : ℂ) =
      ((2 * (2 + φ) - 2 * ((gram a b).1 + (gram a b).2 * φ) : ℝ) : ℂ) := by
    rw [h]
    simp only [value]
    push_cast
    ring
  exact_mod_cast h'

/-- Two different vertices have the distance `2` if and only if they are joined by an edge, and all
other distances are larger. -/
theorem norm_sub_trichotomy (a b : Fin 12) (h : a ≠ b) :
    (∃ x : Face, rank x = 2 ∧ vertex a < x ∧ vertex b < x) ∧ ‖point a - point b‖ = 2 ∨
      (¬ ∃ x : Face, rank x = 2 ∧ vertex a < x ∧ vertex b < x) ∧ 2 < ‖point a - point b‖ := by
  have key : ∀ a b : Fin 12, a ≠ b →
      (∃ i : Fin 56, rank ⟨i⟩ = 2 ∧ vertex a < ⟨i⟩ ∧ vertex b < ⟨i⟩) ∧ gram a b = (0, 1) ∨
      (¬ ∃ i : Fin 56, rank ⟨i⟩ = 2 ∧ vertex a < ⟨i⟩ ∧ vertex b < ⟨i⟩) ∧
        (gram a b = (0, -1) ∨ gram a b = (-2, -1)) := by decide +kernel
  have hφ := Real.one_lt_goldenRatio
  have hn := norm_nonneg (point a - point b)
  have hsq := norm_sub_sq a b
  rw [exists_iff]
  refine (key a b h).imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨h.1, ?_⟩
  · rw [h.2] at hsq
    push_cast at hsq
    nlinarith
  · rcases h.2 with h | h <;> rw [h] at hsq <;> push_cast at hsq <;> nlinarith

theorem two_le_norm_sub {a b : Fin 12} (h : a ≠ b) : 2 ≤ ‖point a - point b‖ :=
  (norm_sub_trichotomy a b h).elim (fun h => h.2.ge) fun h => h.2.le

/-- **Two vertices have minimal distance if and only if they are joined by an edge.** -/
theorem norm_sub_eq_two_iff {a b : Fin 12} (h : a ≠ b) :
    ‖point a - point b‖ = 2 ↔ ∃ x : Face, rank x = 2 ∧ vertex a < x ∧ vertex b < x := by
  rcases norm_sub_trichotomy a b h with h | h
  · exact iff_of_true h.2 h.1
  · exact iff_of_false h.2.ne' h.1

end GreatDodecahedron

open GreatDodecahedron

/-- **The great dodecahedron**: the affine subspaces of `ℂ^3` spanned by its faces. -/
noncomputable def greatDodecahedron : Set (AffineSubspace ℂ (EuclideanSpace ℂ (Fin 3))) :=
  family.faces

/-- The great dodecahedron is a complex polytope. -/
theorem isComplexPolytope_greatDodecahedron : IsComplexPolytope greatDodecahedron :=
  family.isComplexPolytope (fun x y h hr => exists_two x y h hr.ge) connected_hasse

/-- **The great dodecahedron is a regular complex polytope.** -/
theorem isRegularComplexPolytope_greatDodecahedron :
    IsRegularComplexPolytope greatDodecahedron := by
  refine family.isRegularComplexPolytope_of_base isComplexPolytope_greatDodecahedron
    (C₀ := {⊥, ⟨1⟩, ⟨13⟩, ⟨47⟩, ⊤}) ?_ fun D hD => ?_
  · have h : ∀ i ∈ ({0, 1, 13, 47, 55} : Finset (Fin 56)),
        ∀ j ∈ ({0, 1, 13, 47, 55} : Finset (Fin 56)),
          (⟨i⟩ : Face) ≤ ⟨j⟩ ∨ (⟨j⟩ : Face) ≤ ⟨i⟩ := by decide +kernel
    have h' (x : Face) (hx : x ∈ ({⊥, ⟨1⟩, ⟨13⟩, ⟨47⟩, ⊤} : Set Face)) :
        x.idx ∈ ({0, 1, 13, 47, 55} : Finset (Fin 56)) := by
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
    exact fun x hx y hy _ => h _ (h' x hx) _ (h' y hy)
  · have hf : finrank ℂ (EuclideanSpace ℂ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    obtain ⟨x, hx, hx₁⟩ := family.exists_mem_rank_eq hD (k := 1) (by omega)
    obtain ⟨y, hy, hy₁⟩ := family.exists_mem_rank_eq hD (k := 2) (by omega)
    obtain ⟨z, hz, hz₁⟩ := family.exists_mem_rank_eq hD (k := 3) (by omega)
    have hlt {a b : Face} (ha : a ∈ D) (hb : b ∈ D) (h : family.rank a < family.rank b) :
        a < b := (family.le_of_rank_le hD.1 ha hb h.le).lt_of_ne fun h' => h.ne (h' ▸ rfl)
    have heq {a b : Face} (ha : a ∈ D) (hb : b ∈ D) (h : family.rank a = family.rank b) :
        a = b := (family.le_of_rank_le hD.1 ha hb h.le).antisymm
          (family.le_of_rank_le hD.1 hb ha h.ge)
    obtain ⟨e, he, h₁, h₂, h₃⟩ := exists_isRealized hx₁ hy₁ hz₁
      (hlt hx hy (by omega)) (hlt hy hz (by omega))
    obtain ⟨g, hg⟩ := he.symm
    refine ⟨g, e.symm, fun a => map_eq_of_forall_mem_iff g (hg a), fun a ha => ?_⟩
    refine ⟨e a, ?_, e.symm_apply_apply a⟩
    have hra : family.rank a ≤ 4 := by
      have h : ∀ i : Fin 56, Face.rank ⟨i⟩ ≤ 4 := by decide +kernel
      exact h a.idx
    have hcases : family.rank a = 0 ∨ family.rank a = 1 ∨ family.rank a = 2 ∨
        family.rank a = 3 ∨ family.rank a = 4 := by omega
    rcases hcases with h | h | h | h | h
    · rw [heq ha hD.bot_mem (h.trans family.rank_bot.symm), e.map_bot]
      exact .inl rfl
    · rw [heq ha hx (h.trans hx₁.symm), h₁]
      exact .inr (.inl rfl)
    · rw [heq ha hy (h.trans hy₁.symm), h₂]
      exact .inr (.inr (.inl rfl))
    · rw [heq ha hz (h.trans hz₁.symm), h₃]
      exact .inr (.inr (.inr (.inl rfl)))
    · rw [heq ha hD.top_mem (h.trans (by rw [family.rank_top, hf])), e.map_top]
      exact .inr (.inr (.inr (.inr rfl)))

/-- The poset of the faces of the great dodecahedron. -/
noncomputable def greatDodecahedronIso : Face ≃o greatDodecahedron where
  toEquiv := Equiv.ofInjective _ family.toEmbedding.injective
  map_rel_iff' := family.toEmbedding.map_rel_iff

/-- **The faces of the great dodecahedron do not form a lattice**: two of them have no least upper
bound. -/
theorem greatDodecahedron_not_exists_isLUB :
    ∃ F G : greatDodecahedron, ¬ ∃ H, IsLUB {F, G} H := by
  obtain ⟨x, y, h⟩ := not_exists_isLUB
  refine ⟨greatDodecahedronIso x, greatDodecahedronIso y, fun ⟨H, hH⟩ => h
    ⟨greatDodecahedronIso.symm H, ?_⟩⟩
  rw [← Set.image_pair, ← greatDodecahedronIso.apply_symm_apply H] at hH
  exact greatDodecahedronIso.isLUB_image'.1 hH

/-- The reduced Euler characteristic of a pure finite Cohen–Macaulay complex of dimension `d` has
the sign `(-1) ^ d`. -/
theorem zero_le_reducedEulerChar_of_isCohenMacaulay {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {R : Type*} [CommRing R] [Nontrivial R]
    (h : IsCohenMacaulay R K) (hK : K.faces.Finite) (hne : K ≠ ⊥) {d : ℕ} (hd : K.IsPure d) :
    0 ≤ (-1) ^ d * K.reducedEulerChar := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have h' := h.ringHom (Ideal.Quotient.mk m)
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have h'' : @IsCohenMacaulay ι (fun a b => LinearOrder.toDecidableEq a b) (R ⧸ m)
      (Ideal.Quotient.field m).toCommRing K := by convert h'
  let := Ideal.Quotient.field m
  rw [← IsCohenMacaulay.finrank_redHom h'' hK hne hd]
  exact Int.natCast_nonneg _

/-- **The flag complex of the great dodecahedron is not Cohen–Macaulay** over any nontrivial
commutative ring: it is a complex of dimension two with the reduced Euler characteristic `-7`. -/
theorem not_isCohenMacaulay_greatDodecahedron [DecidableEq (ProperFace greatDodecahedron)]
    (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCohenMacaulay R (flagComplex greatDodecahedron) := by
  classical
  intro h
  have h₁ : (flagComplex greatDodecahedron).IsPure 2 :=
    isComplexPolytope_greatDodecahedron.isPure_flagComplex finrank_euclideanSpace_fin
  have h₂ : IsPure (orderComplex Proper).toPreAbstractSimplicialComplex 2 := by
    rw [← FaceNumbers.isPure_map_iff (ι := ProperFace family.faces) _
      family.properFaceIso.toEquiv.toEmbedding]
    exact (congrArg (IsPure · 2) (map_orderComplex_orderIso family.properFaceIso)).mpr h₁
  have h₃ : IsCohenMacaulay R (orderComplex Proper).toPreAbstractSimplicialComplex :=
    (family.isCohenMacaulay_flagComplex_iff (R := R)).1 (by convert h <;> rfl)
  have hne : (orderComplex Proper).toPreAbstractSimplicialComplex ≠ ⊥ := fun h => by
    have hmem : ({⟨⟨1⟩, by decide +kernel⟩} : Finset Proper) ∈
        (orderComplex Proper).toPreAbstractSimplicialComplex := by simp
    rw [h] at hmem
    exact notMem_bot hmem
  have h₄ := (zero_le_reducedEulerChar_of_isCohenMacaulay h₃ (Set.toFinite _) hne h₂).trans_eq
    (congrArg ((-1) ^ 2 * ·)
      ((AbstractSimplicialComplex.toPreAbstractSimplicialComplex_reducedEulerChar _).trans
        reducedEulerChar_proper))
  norm_num at h₄

/-- The flag complex of the great dodecahedron is not homotopy Cohen–Macaulay. -/
theorem not_isHomotopyCohenMacaulay_greatDodecahedron
    [DecidableEq (ProperFace greatDodecahedron)] :
    ¬ IsHomotopyCohenMacaulay (flagComplex greatDodecahedron) := fun h => by
  have := (isComplexPolytope_greatDodecahedron).finite_properFace
  exact not_isCohenMacaulay_greatDodecahedron ℤ h.isCohenMacaulay

end TopComb.ComplexPolytopes
