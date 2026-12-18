module

public import TopComb.Manifold.Surface.A2Complex

/-!
# Subdividing a free edge of a polygon complex

A free edge `i` of disc `j₀` of a polygon complex, divided at the parameter `s ∈ (0, 1)`, becomes
two free edges `i` and `i + 1`; the later edges of the disc move up by one. The homeomorphism
`PolyComplex.SubdivData.homeomorph` is a piecewise linear reparametrization of the boundary circle
of disc `j₀` (`AngleMap.pl`); it carries the points of the old edge `i` at parameters `τ ≤ s` to
the new edge `i` at `τ / s`, and those at `τ ≥ s` to the new edge `i + 1` at
`(τ - s) / (1 - s)`. Subdivisions make the ends of the attaching arcs of 1-handles into vertices.
-/

@[expose] public section

open Set Topology Function Real

noncomputable section

namespace TopComb.Surface

namespace PolyComplex

/-- The data of a subdivision: the free edge `i` of disc `j₀`, divided at `s ∈ (0, 1)`. -/
structure SubdivData (P : PolyComplex) where
  /-- The disc. -/
  j₀ : P.ι
  /-- The free edge. -/
  i : ℕ
  hi : i < P.e j₀
  free : P.pair (j₀, i) = (j₀, i)
  /-- The parameter of the new vertex. -/
  s : ℝ
  hs : s ∈ Ioo (0 : ℝ) 1

namespace SubdivData

variable {P : PolyComplex} (D : SubdivData P)

/-- The new number of an old edge of disc `j₀` other than `i`. -/
def up (k : ℕ) : ℕ := if k ≤ D.i then k else k + 1

/-- The old number of a new edge of disc `j₀`. -/
def down (k : ℕ) : ℕ := if k ≤ D.i then k else k - 1

/-- The old edges to the new ones. -/
def ρ (y : P.ι × ℕ) : P.ι × ℕ := if y.1 = D.j₀ then (y.1, D.up y.2) else y

/-- The new edges to the old ones. -/
def σ (y : P.ι × ℕ) : P.ι × ℕ := if y.1 = D.j₀ then (y.1, D.down y.2) else y

/-- The two halves of the subdivided edge. -/
def IsHalf (y : P.ι × ℕ) : Prop := y = (D.j₀, D.i) ∨ y = (D.j₀, D.i + 1)

theorem down_up (k : ℕ) : D.down (D.up k) = k := by
  unfold up down; split_ifs <;> omega

theorem up_down {k : ℕ} (hk : k ≠ D.i + 1) : D.up (D.down k) = k := by
  unfold up down; split_ifs <;> omega

theorem up_ne {k : ℕ} (hk : k ≠ D.i) : D.up k ≠ D.i ∧ D.up k ≠ D.i + 1 := by
  unfold up; split_ifs <;> omega

theorem up_i : D.up D.i = D.i := by simp [up]

theorem down_eq_i_iff {k : ℕ} : D.down k = D.i ↔ k = D.i ∨ k = D.i + 1 := by
  unfold down; split_ifs <;> omega

theorem ρ_fst (y : P.ι × ℕ) : (D.ρ y).1 = y.1 := by unfold ρ; split_ifs <;> rfl

theorem σ_fst (y : P.ι × ℕ) : (D.σ y).1 = y.1 := by unfold σ; split_ifs <;> rfl

theorem σ_ρ {y : P.ι × ℕ} (hy : y ≠ (D.j₀, D.i)) : D.σ (D.ρ y) = y := by
  obtain ⟨j, k⟩ := y
  unfold σ ρ
  by_cases h : j = D.j₀
  · subst h
    simp [D.down_up k]
  · simp [h]

theorem ρ_σ {y : P.ι × ℕ} (hy : y ≠ (D.j₀, D.i + 1)) : D.ρ (D.σ y) = y := by
  obtain ⟨j, k⟩ := y
  unfold σ ρ
  by_cases h : j = D.j₀
  · subst h
    have : k ≠ D.i + 1 := fun h' => hy (by rw [h'])
    simp [D.up_down this]
  · simp [h]

theorem not_isHalf_ρ {y : P.ι × ℕ} (hy : y ≠ (D.j₀, D.i)) : ¬ D.IsHalf (D.ρ y) := by
  obtain ⟨j, k⟩ := y
  unfold IsHalf ρ
  by_cases h : j = D.j₀
  · subst h
    have : k ≠ D.i := fun h' => hy (by rw [h'])
    have := D.up_ne this
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    omega
  · simp [h]

theorem σ_ne {y : P.ι × ℕ} (hy : ¬ D.IsHalf y) : D.σ y ≠ (D.j₀, D.i) := by
  obtain ⟨j, k⟩ := y
  unfold σ
  by_cases h : j = D.j₀
  · subst h
    simp only [↓reduceIte, ne_eq, Prod.mk.injEq, true_and]
    rw [D.down_eq_i_iff]
    intro h'
    exact hy (h'.elim (fun h'' => Or.inl (by rw [h''])) (fun h'' => Or.inr (by rw [h''])))
  · simp [h]

instance : DecidablePred D.IsHalf := fun y => by unfold IsHalf; infer_instance

/-- The new numbers of edges. -/
def e' (j : P.ι) : ℕ := if j = D.j₀ then P.e D.j₀ + 1 else P.e j

theorem isEdge_ρ {y : P.ι × ℕ} (hy : P.IsEdge y) : (D.ρ y).2 < D.e' (D.ρ y).1 := by
  obtain ⟨j, k⟩ := y
  unfold IsEdge at hy
  unfold ρ e' up
  by_cases h : j = D.j₀
  · subst h; simp only [↓reduceIte] at hy ⊢; split_ifs <;> omega
  · simp only [h, ↓reduceIte]; exact hy

theorem isEdge_σ {y : P.ι × ℕ} (hy : y.2 < D.e' y.1) : P.IsEdge (D.σ y) := by
  obtain ⟨j, k⟩ := y
  unfold IsEdge
  unfold σ e' down at *
  have := D.hi
  by_cases h : j = D.j₀
  · subst h; simp only [↓reduceIte] at hy ⊢; split_ifs <;> omega
  · simp only [h, ↓reduceIte] at hy ⊢; exact hy

theorem pair_σ_ne {y : P.ι × ℕ} (hy : y.2 < D.e' y.1) (h : ¬ D.IsHalf y) :
    P.pair (D.σ y) ≠ (D.j₀, D.i) := by
  intro hp
  apply D.σ_ne h
  rw [← P.pair_pair _ (D.isEdge_σ hy), hp, D.free]

/-- The complex with the subdivided edge. -/
abbrev toComplex : PolyComplex where
  ι := P.ι
  e := D.e'
  e_pos j := by
    unfold e'
    split_ifs
    · omega
    · exact P.e_pos j
  pair y := if D.IsHalf y then y else D.ρ (P.pair (D.σ y))
  inv y := P.inv (D.σ y)
  pair_lt y hy := by
    by_cases h : D.IsHalf y
    · simp only [h, ↓reduceIte]; exact hy
    · simp only [h, ↓reduceIte]
      exact D.isEdge_ρ (P.isEdge_pair (D.isEdge_σ hy))
  pair_pair y hy := by
    by_cases h : D.IsHalf y
    · simp only [h, ↓reduceIte]
    · have hw := D.not_isHalf_ρ (D.pair_σ_ne hy h)
      simp only [h, hw, ↓reduceIte]
      rw [D.σ_ρ (D.pair_σ_ne hy h), P.pair_pair _ (D.isEdge_σ hy), D.ρ_σ (fun h' => h (Or.inr h'))]
  inv_pair y hy := by
    by_cases h : D.IsHalf y
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      rw [D.σ_ρ (D.pair_σ_ne hy h), P.inv_pair _ (D.isEdge_σ hy)]

/-- The breakpoints of the reparametrization of disc `j₀`: the old vertices and the new one. -/
def a (k : ℕ) : ℝ :=
  if k ≤ D.i then (k : ℝ) / P.e D.j₀
  else if k = D.i + 1 then ((D.i : ℝ) + D.s) / P.e D.j₀ else ((k : ℝ) - 1) / P.e D.j₀

theorem e_pos' : (0 : ℝ) < P.e D.j₀ := by exact_mod_cast P.e_pos D.j₀

theorem a_of_le {k : ℕ} (hk : k ≤ D.i) : D.a k = (k : ℝ) / P.e D.j₀ := by
  simp [a, hk]

theorem a_succ_i : D.a (D.i + 1) = ((D.i : ℝ) + D.s) / P.e D.j₀ := by
  simp [a]

theorem a_of_ge {k : ℕ} (hk : D.i + 2 ≤ k) : D.a k = ((k : ℝ) - 1) / P.e D.j₀ := by
  simp [a, show ¬ k ≤ D.i by omega, show k ≠ D.i + 1 by omega]

theorem a_strictMono : StrictMono D.a := by
  have hm := D.e_pos'
  have hs := D.hs
  apply strictMono_nat_of_lt_succ
  intro k
  rcases Nat.lt_or_ge (k + 1) (D.i + 1) with h | h
  · rw [D.a_of_le (by omega), D.a_of_le (by omega)]
    apply div_lt_div_of_pos_right _ hm; push_cast; linarith
  rcases Nat.lt_or_ge k (D.i + 1) with h' | h'
  · have hk : k = D.i := by omega
    subst hk
    rw [D.a_of_le le_rfl, D.a_succ_i]
    apply div_lt_div_of_pos_right _ hm; linarith [hs.1]
  rcases Nat.lt_or_ge k (D.i + 2) with h'' | h''
  · have hk : k = D.i + 1 := by omega
    subst hk
    rw [D.a_succ_i, D.a_of_ge (by omega)]
    apply div_lt_div_of_pos_right _ hm; push_cast; linarith [hs.2]
  · rw [D.a_of_ge h'', D.a_of_ge (by omega)]
    apply div_lt_div_of_pos_right _ hm; push_cast; linarith

/-- The piecewise linear reparametrization of disc `j₀`. -/
def plData : PLData where
  m := P.e D.j₀ + 1
  a := D.a
  b k := (k : ℝ) / ((P.e D.j₀ + 1 : ℕ) : ℝ)
  m_pos := by omega
  a_mono := D.a_strictMono
  b_mono := fun k k' h => div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)
  a_zero := by simp [a]
  a_m := by
    have := D.hi
    rw [D.a_of_ge (by omega)]
    push_cast
    rw [add_sub_cancel_right, div_self D.e_pos'.ne']
  b_zero := by simp
  b_m := div_self (by positivity)

theorem pl_edge {p : ℕ} (hp : p < P.e D.j₀ + 1) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (AngleMap.pl D.plData).diskHomeomorph
        (polarD 1 one_mem_Icc (D.a p + θ * (D.a (p + 1) - D.a p))) =
      edgeDisk (P.e D.j₀ + 1) p θ := by
  rw [AngleMap.diskHomeomorph_polarD]
  rw [show (AngleMap.pl D.plData) (D.a p + θ * (D.a (p + 1) - D.a p)) =
    D.plData.b p + θ * (D.plData.b (p + 1) - D.plData.b p) from AngleMap.pl_affine D.plData hp hθ]
  simp only [plData]
  rw [edgeDisk, edgeTurn]
  congr 1
  push_cast
  field_simp
  ring

/-- The map of the discs: the reparametrization on disc `j₀`. -/
def map : P.Pt → D.toComplex.Pt :=
  sigmaDisk (onDisk D.j₀ (AngleMap.pl D.plData).diskHomeomorph)

theorem map_point {y : P.ι × ℕ} (hy : P.IsEdge y) (hyi : y ≠ (D.j₀, D.i)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : D.map (P.point y τ) = D.toComplex.point (D.ρ y) τ := by
  obtain ⟨j, k⟩ := y
  unfold IsEdge at hy
  simp only at hy
  have hm := D.e_pos'
  simp only [map, point, sigmaDisk, onDisk, ρ]
  by_cases h : j = D.j₀
  · subst h
    have hk : k ≠ D.i := fun h' => hyi (by rw [h'])
    simp only [↓reduceIte]
    refine Sigma.ext rfl (heq_of_eq ?_)
    change _ = edgeDisk (D.e' D.j₀) _ τ
    have he : D.e' D.j₀ = P.e D.j₀ + 1 := by simp [e']
    rw [he]
    unfold up
    split_ifs with hki
    · have hki' : k + 1 ≤ D.i := by omega
      have key : ((k : ℝ) + τ) / P.e D.j₀ = D.a k + τ * (D.a (k + 1) - D.a k) := by
        rw [D.a_of_le hki, D.a_of_le hki']
        push_cast; field_simp; ring
      rw [← D.pl_edge (p := k) (by omega) hτ, edgeDisk, edgeTurn, key]
    · have key : ((k : ℝ) + τ) / P.e D.j₀ = D.a (k + 1) + τ * (D.a (k + 1 + 1) - D.a (k + 1)) := by
        rw [D.a_of_ge (by omega), D.a_of_ge (by omega)]
        push_cast; field_simp; ring
      rw [← D.pl_edge (p := k + 1) (by omega) hτ, edgeDisk, edgeTurn, key]
  · simp only [h, ↓reduceIte, Homeomorph.refl_apply, id]
    refine Sigma.ext rfl (heq_of_eq ?_)
    change _ = edgeDisk (D.e' j) _ τ
    simp [e', h]

theorem map_point_first {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) D.s) :
    D.map (P.point (D.j₀, D.i) τ) = D.toComplex.point (D.j₀, D.i) (τ / D.s) := by
  have hs := D.hs
  have hθ : τ / D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hτ.1 hs.1.le, (div_le_one hs.1).2 hτ.2⟩
  simp only [map, point, sigmaDisk, onDisk, ↓reduceIte]
  refine Sigma.ext rfl (heq_of_eq ?_)
  change _ = edgeDisk (D.e' D.j₀) _ _
  have he : D.e' D.j₀ = P.e D.j₀ + 1 := by simp [e']
  have key : ((D.i : ℝ) + τ) / P.e D.j₀ =
      D.a D.i + τ / D.s * (D.a (D.i + 1) - D.a D.i) := by
    rw [D.a_of_le le_rfl, D.a_succ_i]
    have := D.e_pos'
    have hs0 : D.s ≠ 0 := hs.1.ne'
    field_simp; ring
  rw [he, ← D.pl_edge (p := D.i) (by have := D.hi; omega) hθ, edgeDisk, edgeTurn, key]

theorem map_point_second {τ : ℝ} (hτ : τ ∈ Icc D.s 1) :
    D.map (P.point (D.j₀, D.i) τ) =
      D.toComplex.point (D.j₀, D.i + 1) ((τ - D.s) / (1 - D.s)) := by
  have hs := D.hs
  have h1 : (0 : ℝ) < 1 - D.s := by linarith [hs.2]
  have hθ : (τ - D.s) / (1 - D.s) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hτ.1]) h1.le, (div_le_one h1).2 (by linarith [hτ.2])⟩
  simp only [map, point, sigmaDisk, onDisk, ↓reduceIte]
  refine Sigma.ext rfl (heq_of_eq ?_)
  change _ = edgeDisk (D.e' D.j₀) _ _
  have he : D.e' D.j₀ = P.e D.j₀ + 1 := by simp [e']
  have key : ((D.i : ℝ) + τ) / P.e D.j₀ =
      D.a (D.i + 1) + (τ - D.s) / (1 - D.s) * (D.a (D.i + 1 + 1) - D.a (D.i + 1)) := by
    rw [D.a_succ_i, D.a_of_ge (by omega)]
    have := D.e_pos'
    push_cast
    field_simp
    ring
  rw [he, ← D.pl_edge (p := D.i + 1) (by have := D.hi; omega) hθ, edgeDisk, edgeTurn, key]

theorem toComplex_pair_ρ {y : P.ι × ℕ} (hy : y ≠ (D.j₀, D.i)) :
    D.toComplex.pair (D.ρ y) = D.ρ (P.pair y) := by
  change (if D.IsHalf (D.ρ y) then D.ρ y else D.ρ (P.pair (D.σ (D.ρ y)))) = _
  rw [ite_eq_right (D.not_isHalf_ρ hy), D.σ_ρ hy]

/-- **Subdividing a free edge** does not change the space. -/
def homeomorph : P.Space ≃ₜ D.toComplex.Space :=
  P.homeomorphOfMap D.toComplex D.map (continuous_sigmaDisk _) (surjective_sigmaDisk _)
    (fun a b h => by rw [injective_sigmaDisk _ h]; exact .refl _)
    (by
      rintro a b ⟨y, hy, hne, τ, hτ, rfl, rfl⟩
      have hyi : y ≠ (D.j₀, D.i) := fun h => hne (by rw [h, D.free])
      have hpi : P.pair y ≠ (D.j₀, D.i) := fun h => hyi (by
        rw [← P.pair_pair y hy, h, D.free])
      refine .rel _ _ ⟨D.ρ y, D.isEdge_ρ hy, ?_, τ, hτ, D.map_point hy hyi hτ, ?_⟩
      · rw [D.toComplex_pair_ρ hyi]
        intro h
        apply hne
        have := congrArg D.σ h
        rwa [D.σ_ρ hpi, D.σ_ρ hyi] at this
      · rw [D.map_point (P.isEdge_pair hy) hpi (flipParam_mem hτ), D.toComplex_pair_ρ hyi]
        change _ = D.toComplex.point _ (flipParam (P.inv (D.σ (D.ρ y))) τ)
        rw [D.σ_ρ hyi])
    (by
      rintro c d ⟨y', hy', hne, τ, hτ, rfl, rfl⟩
      have hh : ¬ D.IsHalf y' := fun h => hne (by
        change (if D.IsHalf y' then y' else _) = y'
        rw [ite_eq_left h])
      have hy := D.isEdge_σ hy'
      have hyi := D.σ_ne hh
      have hpi := D.pair_σ_ne hy' hh
      have hρ : D.ρ (D.σ y') = y' := D.ρ_σ (fun h => hh (Or.inr h))
      refine ⟨P.point (D.σ y') τ, P.point (P.pair (D.σ y')) (flipParam (P.inv (D.σ y')) τ),
        ?_, ?_, .rel _ _ ⟨D.σ y', hy, ?_, τ, hτ, rfl, rfl⟩⟩
      · rw [D.map_point hy hyi hτ, hρ]
      · rw [D.map_point (P.isEdge_pair hy) hpi (flipParam_mem hτ)]
        change _ = D.toComplex.point (if D.IsHalf y' then y' else D.ρ (P.pair (D.σ y'))) _
        rw [ite_eq_right hh]
      · intro h
        apply hne
        change (if D.IsHalf y' then y' else D.ρ (P.pair (D.σ y'))) = y'
        rw [ite_eq_right hh, h, hρ])

theorem homeomorph_proj (a : P.Pt) : D.homeomorph (P.proj a) = D.toComplex.proj (D.map a) :=
  homeomorphOfMap_proj _ _ _ _ _ _ _ _ _

/-- The new edge `i` is the first part of the old edge `i`. -/
theorem homeomorph_proj_first {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) D.s) :
    D.homeomorph (P.proj (P.point (D.j₀, D.i) τ)) =
      D.toComplex.proj (D.toComplex.point (D.j₀, D.i) (τ / D.s)) := by
  rw [homeomorph_proj, D.map_point_first hτ]

/-- The new edge `i + 1` is the second part of the old edge `i`. -/
theorem homeomorph_proj_second {τ : ℝ} (hτ : τ ∈ Icc D.s 1) :
    D.homeomorph (P.proj (P.point (D.j₀, D.i) τ)) =
      D.toComplex.proj (D.toComplex.point (D.j₀, D.i + 1) ((τ - D.s) / (1 - D.s))) := by
  rw [homeomorph_proj, D.map_point_second hτ]

/-- The other edges are renumbered by `ρ`. -/
theorem homeomorph_proj_point {y : P.ι × ℕ} (hy : P.IsEdge y) (hyi : y ≠ (D.j₀, D.i)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    D.homeomorph (P.proj (P.point y τ)) = D.toComplex.proj (D.toComplex.point (D.ρ y) τ) := by
  rw [homeomorph_proj, D.map_point hy hyi hτ]

/-- The two halves are free edges of the new complex. -/
theorem toComplex_pair_half {y : P.ι × ℕ} (hy : D.IsHalf y) : D.toComplex.pair y = y := by
  change (if D.IsHalf y then y else _) = y
  rw [ite_eq_left hy]

end SubdivData

end PolyComplex

end TopComb.Surface
