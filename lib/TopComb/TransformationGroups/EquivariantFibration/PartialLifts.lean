module

public import TopComb.TransformationGroups.NumerableRefinement
public import TopComb.TransformationGroups.RankCovers
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Lifting an equivariant homotopy in steps

The gluing argument in the proof of the local-to-global theorem for `G`-fibrations (W. Hurewicz;
A. Dold, *Partitions of unity in the theory of fibrations*, Ann. of Math. 78 (1963), Theorem 4.8).
It is separated here from fibrations: `H : [0, 1] × X → B` is a homotopy on a `G`-space `X` which
is to be lifted along a map `p : E → B`, starting with `f : X → E`.

* `TopComb.IsLiftUpTo G p f H τ L`: `L` is an equivariant lift of `H` up to the time `τ(x)`, and is
  constant afterwards.
* `TopComb.LiftsOver G p H W`: for a set `W ⊆ X × [0, 1]`, the homotopy `H` can be lifted along
  times which stay in `W`.
* `TopComb.exists_lift_of_liftsOver`: if there is a partition of unity on `X × [0, 1]` by
  `G`-invariant functions `ρ_i` such that `H` can be lifted over each `{ρ_i ≠ 0}`, then `H` has an
  equivariant lift with start `f`.

The group `G` carries no topology in this file, and `X` need not satisfy any separation or
paracompactness condition. The sets on which the local lifts are defined are open `G`-subsets of
`X`.
-/

@[expose] public section

open Set Topology unitInterval Filter Function

namespace TopComb

variable (G : Type*) [Group G] {X E B : Type*} [TopologicalSpace X] [TopologicalSpace E]
  [MulAction G X] [MulAction G E]

/-- `L` is an equivariant **lift of `H` up to the time `τ`**, with start `f`: it lies over
`H(t, x)` for `t ≤ τ(x)` and is constant from `τ(x)` on. -/
structure IsLiftUpTo (p : E → B) (f : X → E) (H : I × X → B) (τ : X → I) (L : C(I × X, E)) :
    Prop where
  /-- The partial lift is equivariant. -/
  map_smul : ∀ (g : G) t x, L (t, g • x) = g • L (t, x)
  /-- It lies over `H` up to the time `τ`. -/
  proj_eq : ∀ t x, p (L (t, x)) = H (min t (τ x), x)
  /-- It starts with `f`. -/
  zero_eq : ∀ x, L (0, x) = f x
  /-- It is constant after the time `τ`. -/
  const : ∀ t x, τ x ≤ t → L (t, x) = L (τ x, x)

/-- Every lift up to the time `τ₁` can be changed, in the points `x` with `τ₁(x) ≠ τ₂(x)` only, to
a lift up to the time `τ₂`. -/
def LiftsAdvance (p : E → B) (f : X → E) (H : I × X → B) (τ₁ τ₂ : X → I) : Prop :=
  ∀ L₁, IsLiftUpTo G p f H τ₁ L₁ →
    ∃ L₂, IsLiftUpTo G p f H τ₂ L₂ ∧ ∀ t x, τ₁ x = τ₂ x → L₂ (t, x) = L₁ (t, x)

/-- The homotopy `H` **can be lifted over** a set `W ⊆ X × [0, 1]`: if `θ(s, x)` is a family of
times on an open `G`-subset `O` of `X` with `(x, θ(s, x)) ∈ W`, then the homotopy
`(s, x) ↦ H(θ(s, x), x)` has an equivariant lift with each prescribed start. -/
def LiftsOver (p : E → B) (H : I × X → B) (W : Set (X × I)) : Prop :=
  ∀ (O : SubMulAction G X), IsOpen (O : Set X) → ∀ θ : C(I × O, I),
    (∀ (g : G) s x, θ (s, g • x) = θ (s, x)) → (∀ s (x : O), ((x : X), θ (s, x)) ∈ W) →
    ∀ k : C(O, E), (∀ (g : G) x, k (g • x) = g • k x) →
      (∀ x : O, p (k x) = H (θ (0, x), x)) →
      ∃ K : C(I × O, E), (∀ (g : G) s x, K (s, g • x) = g • K (s, x)) ∧
        (∀ s (x : O), p (K (s, x)) = H (θ (s, x), x)) ∧ ∀ x, K (0, x) = k x

variable {G} {p : E → B} {f : X → E} {H : I × X → B}

/-- Lifts can be continued to the same time. -/
theorem LiftsAdvance.of_eq {τ₁ τ₂ : X → I} (h : ∀ x, τ₁ x = τ₂ x) :
    LiftsAdvance G p f H τ₁ τ₂ := by
  obtain rfl : τ₁ = τ₂ := funext h
  exact fun L₁ h₁ => ⟨L₁, h₁, fun _ _ _ => rfl⟩

/-- Lifts can be continued in two steps. -/
theorem LiftsAdvance.trans {τ₁ τ₂ τ₃ : X → I} (h₁₂ : LiftsAdvance G p f H τ₁ τ₂)
    (h₂₃ : LiftsAdvance G p f H τ₂ τ₃) (hle : ∀ x, τ₁ x ≤ τ₂ x) (hle' : ∀ x, τ₂ x ≤ τ₃ x) :
    LiftsAdvance G p f H τ₁ τ₃ := by
  intro L₁ h₁
  obtain ⟨L₂, h₂, he⟩ := h₁₂ L₁ h₁
  obtain ⟨L₃, h₃, he'⟩ := h₂₃ L₂ h₂
  refine ⟨L₃, h₃, fun t x hx => ?_⟩
  have h : τ₁ x = τ₂ x := le_antisymm (hle x) (hx ▸ hle' x)
  exact (he' t x (h.symm.trans hx)).trans (he t x h)

/-! ### One step -/

/-- **One step.** A lift can be continued from `τ₁` to `τ₂` if `H` can be lifted over an open
`G`-set `W` which contains `(x, t)` for `x` in the closure of `{τ₁ < τ₂}` and
`τ₁(x) ≤ t ≤ τ₂(x)`. -/
theorem LiftsOver.liftsAdvance {W : Set (X × I)} (hW : LiftsOver G p H W) (hWo : IsOpen W)
    (hWi : ∀ (g : G) x t, (x, t) ∈ W → (g • x, t) ∈ W) (τ₁ τ₂ : C(X, I))
    (hi₁ : ∀ (g : G) x, τ₁ (g • x) = τ₁ x) (hi₂ : ∀ (g : G) x, τ₂ (g • x) = τ₂ x)
    (hle : ∀ x, τ₁ x ≤ τ₂ x)
    (hcl : ∀ x ∈ closure {x | τ₁ x < τ₂ x}, ∀ t ∈ Icc (τ₁ x) (τ₂ x), (x, t) ∈ W) :
    LiftsAdvance G p f H τ₁ τ₂ := by
  classical
  intro L₁ h₁
  -- the time `min(τ₂(x), τ₁(x) + s)`
  let c : C(I × X, I) := ⟨fun z => projIcc 0 1 zero_le_one (min (τ₂ z.2 : ℝ) (τ₁ z.2 + z.1)),
    continuous_projIcc.comp (by fun_prop)⟩
  have hcv (s : I) (x : X) : (c (s, x) : ℝ) = min (τ₂ x : ℝ) (τ₁ x + s) := by
    change ((projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
    rw [projIcc_of_mem zero_le_one ⟨le_min (τ₂ x).2.1 (add_nonneg (τ₁ x).2.1 s.2.1),
      (min_le_left _ _).trans (τ₂ x).2.2⟩]
  have hle' (x : X) : (τ₁ x : ℝ) ≤ τ₂ x := hle x
  have hcm (s : I) (x : X) : c (s, x) ∈ Icc (τ₁ x) (τ₂ x) := by
    constructor
    · rw [← Subtype.coe_le_coe, hcv]
      exact le_min (hle' x) (le_add_of_nonneg_right s.2.1)
    · rw [← Subtype.coe_le_coe, hcv]
      exact min_le_left _ _
  have hc0 (x : X) : c (0, x) = τ₁ x := by
    apply Subtype.ext
    rw [hcv]
    simp [hle' x]
  have hci (g : G) (s : I) (x : X) : c (s, g • x) = c (s, x) := by
    change projIcc 0 1 zero_le_one _ = projIcc 0 1 zero_le_one _
    simp only [hi₁, hi₂]
  -- the set where the whole step stays in `W`
  let O : SubMulAction G X :=
    { carrier := {x | ∀ s, (x, c (s, x)) ∈ W}
      smul_mem' := fun g x hx s => by
        rw [hci]
        exact hWi g x _ (hx s) }
  have hO : IsOpen (O : Set X) := by
    have h : (O : Set X) = (Prod.snd '' {z : I × X | (z.2, c z) ∉ W})ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_image, Prod.exists, exists_eq_right, not_exists]
      exact ⟨fun h s hs => hs (h s), fun h s => not_not.1 (h s)⟩
    rw [h, isOpen_compl_iff]
    exact isClosedMap_snd_of_compactSpace _ ((hWo.preimage (by fun_prop)).isClosed_compl)
  have hclO (x : X) (hx : x ∈ closure {x | τ₁ x < τ₂ x}) : x ∈ O := fun s =>
    hcl x hx _ (hcm s x)
  have hnot (x : X) (hx : x ∉ closure {x | τ₁ x < τ₂ x}) : τ₁ x = τ₂ x :=
    le_antisymm (hle x) (not_lt.1 fun h => hx (subset_closure h))
  obtain ⟨K, hKe, hKp, hK0⟩ := hW O hO ⟨fun z => c (z.1, z.2), by fun_prop⟩
    (fun g s x => hci g s x) (fun s x => x.2 s) ⟨fun x => L₁ (τ₁ x, x), by fun_prop⟩
    (fun g x => by
      change L₁ (τ₁ (g • (x : X)), g • (x : X)) = _
      rw [hi₁, h₁.map_smul]
      rfl)
    (fun x => by
      change p (L₁ (τ₁ x, x)) = H (c (0, x), x)
      rw [h₁.proj_eq, min_self, hc0])
  -- the time in the lift `K` which corresponds to the time `t`
  let r : C(I × X, I) := ⟨fun z => projIcc 0 1 zero_le_one (min (z.1 : ℝ) (τ₂ z.2) - τ₁ z.2),
    continuous_projIcc.comp (by fun_prop)⟩
  have hr0 (t : I) (x : X) (h : t ≤ τ₁ x ∨ τ₁ x = τ₂ x) : r (t, x) = 0 := by
    refine projIcc_of_le_left zero_le_one (sub_nonpos.2 ?_)
    rcases h with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans_eq (congrArg Subtype.val h.symm)
  have hcr (t : I) (x : X) (h : τ₁ x ≤ t) : c (r (t, x), x) = min t (τ₂ x) := by
    have h' : (τ₁ x : ℝ) ≤ t := h
    have hv : (r (t, x) : ℝ) = min (t : ℝ) (τ₂ x) - τ₁ x := by
      change ((projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
      rw [projIcc_of_mem zero_le_one ⟨sub_nonneg.2 (le_min h' (hle' x)), ?_⟩]
      linarith [min_le_left (t : ℝ) (τ₂ x), t.2.2, (τ₁ x).2.1]
    apply Subtype.ext
    rw [hcv, hv, add_sub_cancel, min_eq_right (min_le_right _ _)]
    rfl
  have hri (g : G) (t : I) (x : X) : r (t, g • x) = r (t, x) := by
    change projIcc 0 1 zero_le_one _ = projIcc 0 1 zero_le_one _
    simp only [hi₁, hi₂]
  let F : I × O → E := fun z => if z.1 ≤ τ₁ z.2 then L₁ (z.1, z.2) else K (r (z.1, z.2), z.2)
  have hF : Continuous F := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) fun z hz => ?_
    rw [hr0 _ _ (Or.inl hz.le), hK0, hz]
    rfl
  let R : I × X → E := fun z => if h : z.2 ∈ O then F (z.1, ⟨z.2, h⟩) else L₁ z
  have hRO (t : I) (x : O) : R (t, x) = F (t, x) := dite_eq_left x.2
  have hRe (t : I) (x : X) (h : τ₁ x = τ₂ x) : R (t, x) = L₁ (t, x) := by
    by_cases hx : x ∈ O
    · refine (hRO t ⟨x, hx⟩).trans ?_
      change (if _ then _ else _) = _
      split_ifs with ht
      · rfl
      · rw [hr0 t x (Or.inr h), hK0]
        exact (h₁.const t x (le_of_not_ge ht)).symm
    · exact dite_eq_right hx
  have hR : Continuous R := by
    refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    by_cases hx : x ∈ O
    · have he : IsOpenEmbedding (Prod.map id Subtype.val : I × O → I × X) :=
        IsOpenEmbedding.id.prodMap hO.isOpenEmbedding_subtypeVal
      refine (he.continuousAt_iff (x := (t, ⟨x, hx⟩))).1 ?_
      exact (hF.congr fun z => (hRO z.1 z.2).symm).continuousAt
    · have hx' : x ∉ closure {x | τ₁ x < τ₂ x} := fun h => hx (hclO x h)
      refine (L₁.continuous.continuousAt (x := (t, x))).congr ?_
      have : ∀ᶠ y in 𝓝 x, y ∉ closure {x | τ₁ x < τ₂ x} :=
        isClosed_closure.isOpen_compl.mem_nhds hx'
      filter_upwards [continuous_snd.continuousAt.eventually this] with z hz
      exact (hRe z.1 z.2 (hnot _ hz)).symm
  refine ⟨⟨R, hR⟩, ⟨fun g t x => ?_, fun t x => ?_, fun x => ?_, fun t x ht => ?_⟩, hRe⟩
  · change R (t, g • x) = g • R (t, x)
    by_cases hx : x ∈ O
    · refine (hRO t (g • ⟨x, hx⟩)).trans (Eq.trans ?_ (congrArg (g • ·) (hRO t ⟨x, hx⟩).symm))
      change (if t ≤ τ₁ (g • x) then L₁ (t, g • x) else K (r (t, g • x), g • ⟨x, hx⟩)) =
        g • if t ≤ τ₁ x then L₁ (t, x) else K (r (t, x), ⟨x, hx⟩)
      rw [hi₁, hri]
      split_ifs
      · exact h₁.map_smul g t x
      · exact hKe g _ _
    · have hgx : g • x ∉ O := fun h => hx (by simpa using O.smul_mem g⁻¹ h)
      change (if h : g • x ∈ O then _ else _) = g • if h : x ∈ O then _ else _
      rw [dite_eq_right hx, dite_eq_right hgx]
      exact h₁.map_smul g t x
  · change p (R (t, x)) = _
    by_cases hx : x ∈ O
    · rw [hRO t ⟨x, hx⟩]
      change p (if t ≤ τ₁ x then L₁ (t, x) else K (r (t, x), ⟨x, hx⟩)) = _
      split_ifs with ht
      · rw [h₁.proj_eq, min_eq_left ht, min_eq_left (ht.trans (hle x))]
      · rw [hKp]
        exact congrArg (fun s => H (s, x)) (hcr t x (le_of_not_ge ht))
    · have he := hnot x fun h => hx (hclO x h)
      rw [hRe t x he, h₁.proj_eq, he]
  · change R (0, x) = _
    by_cases hx : x ∈ O
    · rw [hRO 0 ⟨x, hx⟩]
      exact (ite_eq_left (show (0 : I) ≤ τ₁ x from (τ₁ x).2.1)).trans (h₁.zero_eq x)
    · exact (dite_eq_right hx).trans (h₁.zero_eq x)
  · change R (t, x) = R (τ₂ x, x)
    by_cases he : τ₁ x = τ₂ x
    · rw [hRe _ _ he, hRe _ _ he, ← he]
      exact h₁.const t x (he ▸ ht)
    · have hlt : τ₁ x < τ₂ x := lt_of_le_of_ne (hle x) he
      have hx : x ∈ O := hclO x (subset_closure hlt)
      rw [hRO t ⟨x, hx⟩, hRO (τ₂ x) ⟨x, hx⟩]
      refine (ite_eq_right (not_le.2 (hlt.trans_le ht))).trans
        (Eq.trans ?_ (ite_eq_right (not_le.2 hlt)).symm)
      refine congrArg (fun s => K (s, ⟨x, hx⟩)) ?_
      have ht' : (τ₂ x : ℝ) ≤ t := ht
      change projIcc 0 1 zero_le_one _ = projIcc 0 1 zero_le_one _
      simp only [min_eq_right ht', min_self]

/-! ### The steps of a subdivision -/

/-- The point `j / (m + 1)` of `[0, 1]`, equal to `1` for `j > m`. -/
private noncomputable def node (m j : ℕ) : I :=
  projIcc 0 1 zero_le_one ((j : ℝ) / (m + 1 : ℝ))

private theorem node_zero (m : ℕ) : node m 0 = 0 :=
  projIcc_of_le_left zero_le_one (by simp)

private theorem node_last (m : ℕ) : node m (m + 1) = 1 := by
  refine projIcc_of_right_le zero_le_one ?_
  rw [Nat.cast_add_one, div_self (by positivity)]

private theorem coe_node {m j : ℕ} (h : j ≤ m + 1) : (node m j : ℝ) = (j : ℝ) / (m + 1 : ℝ) := by
  unfold node
  rw [projIcc_of_mem zero_le_one ⟨by positivity, ?_⟩]
  exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

private theorem node_le_succ (m j : ℕ) : node m j ≤ node m (j + 1) :=
  monotone_projIcc zero_le_one (by gcongr; simp)

/-- **The steps of a subdivision.** A lift can be continued from `τ₁` to `τ₂` if there are a
subdivision of `[0, 1]` into `m + 1` segments and open `G`-sets `W_{a(k)}` over which `H` can be
lifted, such that `{x} × segment_k ⊆ W_{a(k)}` for all `x` in the closure of `{τ₁ < τ₂}`. -/
theorem liftsAdvance_of_segments {ι : Type*} {W : ι → Set (X × I)}
    (hW : ∀ i, LiftsOver G p H (W i)) (hWo : ∀ i, IsOpen (W i))
    (hWi : ∀ i (g : G) x t, (x, t) ∈ W i → (g • x, t) ∈ W i) (τ₁ τ₂ : C(X, I))
    (hi₁ : ∀ (g : G) x, τ₁ (g • x) = τ₁ x) (hi₂ : ∀ (g : G) x, τ₂ (g • x) = τ₂ x)
    (hle : ∀ x, τ₁ x ≤ τ₂ x) (m : ℕ) (a : Fin (m + 1) → ι)
    (hcl : ∀ x ∈ closure {x | τ₁ x < τ₂ x}, ∀ k, ∀ t ∈ DoldRefinement.segment 0 m k,
      (x, t) ∈ W (a k)) :
    LiftsAdvance G p f H τ₁ τ₂ := by
  let θ : ℕ → C(X, I) := fun j => ⟨fun x => max (τ₁ x) (min (τ₂ x) (node m j)), by fun_prop⟩
  have hθi (j : ℕ) (g : G) (x : X) : θ j (g • x) = θ j x := by
    change max _ (min _ _) = max _ (min _ _)
    rw [hi₁, hi₂]
  have hθle (j : ℕ) (x : X) : τ₁ x ≤ θ j x := le_max_left _ _
  have hθs (j : ℕ) (x : X) : θ j x ≤ θ (j + 1) x :=
    max_le_max_left _ (min_le_min_left _ (node_le_succ m j))
  have key (j : ℕ) (hj : j ≤ m + 1) : LiftsAdvance G p f H τ₁ (θ j) := by
    induction j with
    | zero =>
      refine LiftsAdvance.of_eq fun x => ?_
      change _ = max _ (min _ _)
      rw [node_zero, min_eq_right unitInterval.nonneg', max_eq_left unitInterval.nonneg']
    | succ j ih =>
      refine (ih (by omega)).trans ?_ (hθle j) (hθs j)
      let k : Fin (m + 1) := ⟨j, by omega⟩
      refine (hW (a k)).liftsAdvance (hWo _) (hWi _) (θ j) (θ (j + 1)) (hθi j) (hθi (j + 1))
        (hθs j) fun x hx t ht => ?_
      have h1 : {x | θ j x < θ (j + 1) x} ⊆ {x | τ₁ x < τ₂ x} := by
        intro y hy
        by_contra h
        have h' : τ₁ y = τ₂ y := le_antisymm (hle y) (not_lt.1 h)
        refine (show θ j y < θ (j + 1) y from hy).ne ?_
        change max _ (min _ _) = max _ (min _ _)
        rw [← h', max_eq_left (min_le_left _ _), max_eq_left (min_le_left _ _)]
      have h2 : closure {x | θ j x < θ (j + 1) x} ⊆
          {x | node m j ≤ τ₂ x ∧ τ₁ x ≤ node m (j + 1)} := by
        refine closure_minimal (fun y hy => ?_) ((isClosed_le continuous_const τ₂.continuous).inter
          (isClosed_le τ₁.continuous continuous_const))
        by_contra h
        refine (show θ j y < θ (j + 1) y from hy).ne ?_
        change max _ (min _ _) = max _ (min _ _)
        rcases not_and_or.1 h with h | h
        · rw [min_eq_left (not_le.1 h).le,
            min_eq_left ((not_le.1 h).le.trans (node_le_succ m j))]
        · have h3 := (min_le_right (τ₂ y) _).trans (not_le.1 h).le
          rw [max_eq_left h3, max_eq_left ((min_le_min_left _ (node_le_succ m j)).trans h3)]
      obtain ⟨h3, h4⟩ := h2 hx
      refine hcl x (closure_mono h1 hx) k t ⟨?_, ?_⟩
      · have : node m j ≤ t := ((min_eq_right h3).symm.trans_le (le_max_right _ _)).trans ht.1
        have : (node m j : ℝ) ≤ t := this
        rwa [coe_node (by omega), ← sub_zero (j : ℝ), ← Nat.cast_zero (R := ℝ)] at this
      · have : t ≤ node m (j + 1) := ht.2.trans (max_le h4 (min_le_right _ _))
        have : (t : ℝ) ≤ node m (j + 1) := this
        rwa [coe_node (by omega), Nat.cast_add_one, ← add_zero ((j : ℝ) + 1),
          ← Nat.cast_zero (R := ℝ)] at this
  have hlast := key (m + 1) le_rfl
  have : θ (m + 1) = τ₂ := ContinuousMap.ext fun x => by
    change max _ (min _ _) = _
    rw [node_last, min_eq_left unitInterval.le_one', max_eq_right (hle x)]
  rwa [this] at hlast

/-! ### Disjoint open sets -/

/-- **Disjoint pieces.** Let the closure of `{τ₁ < τ₂}` be contained in a union of disjoint open
`G`-sets `V_k`. A lift can be continued from `τ₁` to `τ₂` if it can be continued from `τ₁` to each
time `τ ≥ τ₁` for which the closure of `{τ₁ < τ}` lies in one of the sets `V_k`. -/
theorem liftsAdvance_of_disjoint {κ : Type*} {V : κ → Set X} (hVo : ∀ k, IsOpen (V k))
    (hVd : ∀ k l x, x ∈ V k → x ∈ V l → k = l)
    (hVi : ∀ k (g : G) x, x ∈ V k → g • x ∈ V k) (τ₁ τ₂ : C(X, I))
    (hi₁ : ∀ (g : G) x, τ₁ (g • x) = τ₁ x) (hi₂ : ∀ (g : G) x, τ₂ (g • x) = τ₂ x)
    (hle : ∀ x, τ₁ x ≤ τ₂ x) (hcl : closure {x | τ₁ x < τ₂ x} ⊆ ⋃ k, V k)
    (hV : ∀ k (τ : C(X, I)), (∀ (g : G) x, τ (g • x) = τ x) → (∀ x, τ₁ x ≤ τ x) →
      closure {x | τ₁ x < τ x} ⊆ V k → LiftsAdvance G p f H τ₁ τ) :
    LiftsAdvance G p f H τ₁ τ₂ := by
  classical
  intro L₁ h₁
  have hnot (x : X) (hx : x ∉ closure {x | τ₁ x < τ₂ x}) : τ₁ x = τ₂ x :=
    le_antisymm (hle x) (not_lt.1 fun h => hx (subset_closure h))
  have hVi' (k : κ) (g : G) (x : X) : g • x ∈ V k ↔ x ∈ V k :=
    ⟨fun h => by simpa using hVi k g⁻¹ _ h, hVi k g x⟩
  -- the time `τ₂` on `V_k`, and `τ₁` elsewhere
  let τ : κ → X → I := fun k x => if x ∈ V k then τ₂ x else τ₁ x
  have hτ₂ (k : κ) (x : X) (hx : x ∈ V k) : τ k x = τ₂ x := ite_eq_left hx
  have hτe (k : κ) (x : X) (hx : τ₁ x = τ₂ x) : τ k x = τ₁ x := by
    change (if _ then _ else _) = _
    rw [hx, ite_self]
  have hτc (k : κ) : Continuous (τ k) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ closure {x | τ₁ x < τ₂ x}
    · obtain ⟨l, hl⟩ := mem_iUnion.1 (hcl hx)
      by_cases hkl : k = l
      · subst hkl
        refine τ₂.continuous.continuousAt.congr ?_
        filter_upwards [(hVo k).mem_nhds hl] with y hy using (hτ₂ k y hy).symm
      · refine τ₁.continuous.continuousAt.congr ?_
        filter_upwards [(hVo l).mem_nhds hl] with y hy
        exact (ite_eq_right fun h => hkl (hVd k l y h hy)).symm
    · refine τ₁.continuous.continuousAt.congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact (hτe k y (hnot y hy)).symm
  have hτle (k : κ) (x : X) : τ₁ x ≤ τ k x := by
    change _ ≤ if _ then _ else _
    split_ifs
    exacts [hle x, le_rfl]
  have hlt (k : κ) : {x | τ₁ x < τ k x} ⊆ V k ∩ {x | τ₁ x < τ₂ x} := by
    intro x hx
    by_cases h : x ∈ V k
    · exact ⟨h, by rwa [mem_ofPred_eq, hτ₂ k x h] at hx⟩
    · have hx' : τ₁ x < τ k x := hx
      rw [show τ k x = τ₁ x from ite_eq_right h] at hx'
      exact absurd hx' (lt_irrefl _)
  have hτcl (k : κ) : closure {x | τ₁ x < τ k x} ⊆ V k := by
    intro x hx
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hcl (closure_mono ((hlt k).trans inter_subset_right) hx))
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx _ (hVo l) hl
    rwa [hVd k l y (hlt k hy').1 hy]
  choose Λ hΛ hΛe using fun k => hV k ⟨τ k, hτc k⟩ (fun g x => by
    change (if _ then _ else _) = if _ then _ else _
    simp only [hVi', hi₁, hi₂]) (hτle k) (hτcl k) L₁ h₁
  let R : I × X → E := fun z => if h : ∃ k, z.2 ∈ V k then Λ h.choose z else L₁ z
  have hRV (k : κ) (t : I) (x : X) (hx : x ∈ V k) : R (t, x) = Λ k (t, x) := by
    have h : ∃ k, x ∈ V k := ⟨k, hx⟩
    refine (dite_eq_left (c := ∃ k, (t, x).2 ∈ V k) h).trans ?_
    rw [hVd _ _ x h.choose_spec hx]
  have hRe (t : I) (x : X) (h : τ₁ x = τ₂ x) : R (t, x) = L₁ (t, x) := by
    by_cases hx : ∃ k, x ∈ V k
    · obtain ⟨k, hk⟩ := hx
      exact (hRV k t x hk).trans (hΛe k t x (hτe k x h).symm)
    · exact dite_eq_right hx
  have hR : Continuous R := by
    refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    by_cases hx : x ∈ closure {x | τ₁ x < τ₂ x}
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hcl hx)
      refine ((Λ k).continuous.continuousAt (x := (t, x))).congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually ((hVo k).mem_nhds hk)] with z hz
      exact (hRV k z.1 z.2 hz).symm
    · refine (L₁.continuous.continuousAt (x := (t, x))).congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (isClosed_closure.isOpen_compl.mem_nhds hx)] with z hz
      exact (hRe z.1 z.2 (hnot _ hz)).symm
  have hcase (x : X) : (∃ k, x ∈ V k) ∨ τ₁ x = τ₂ x := by
    by_cases hx : x ∈ closure {x | τ₁ x < τ₂ x}
    · exact Or.inl (mem_iUnion.1 (hcl hx))
    · exact Or.inr (hnot x hx)
  refine ⟨⟨R, hR⟩, ⟨fun g t x => ?_, fun t x => ?_, fun x => ?_, fun t x ht => ?_⟩, hRe⟩
  · change R (t, g • x) = g • R (t, x)
    rcases hcase x with ⟨k, hk⟩ | hx
    · rw [hRV k t x hk, hRV k t _ (hVi k g x hk), (hΛ k).map_smul]
    · rw [hRe t x hx, hRe t _ (by rw [hi₁, hi₂, hx]), h₁.map_smul]
  · change p (R (t, x)) = _
    rcases hcase x with ⟨k, hk⟩ | hx
    · rw [hRV k t x hk, (hΛ k).proj_eq]
      exact congrArg (fun s => H (min t s, x)) (hτ₂ k x hk)
    · rw [hRe t x hx, h₁.proj_eq, hx]
  · change R (0, x) = _
    rcases hcase x with ⟨k, hk⟩ | hx
    · rw [hRV k 0 x hk, (hΛ k).zero_eq]
    · rw [hRe 0 x hx, h₁.zero_eq]
  · change R (t, x) = R (τ₂ x, x)
    rcases hcase x with ⟨k, hk⟩ | hx
    · rw [hRV k t x hk, hRV k _ x hk]
      have := (hΛ k).const t x ((hτ₂ k x hk).trans_le ht)
      rwa [show (⟨τ k, hτc k⟩ : C(X, I)) x = τ₂ x from hτ₂ k x hk] at this
    · rw [hRe t x hx, hRe _ x hx, ← hx]
      exact h₁.const t x (hx ▸ ht)

/-! ### The local-to-global argument -/

/-- **Lifting over a numerable cover.** Let `X` be a `G`-space, `H : [0, 1] × X → B` a homotopy and
`f : X → E` an equivariant map with `p f = H(0, -)`. Let `(ρ_i)` be a locally finite partition of
unity on `X × [0, 1]` by functions invariant under the action of `G` on `X`. If `H` can be lifted
equivariantly over each set `{ρ_i ≠ 0}`, then `H` has an equivariant lift with start `f`. -/
theorem exists_lift_of_liftsOver {ι : Type*} (ρ : PartitionOfUnity ι (X × I))
    (hρ : ∀ i (g : G) x t, ρ i (g • x, t) = ρ i (x, t))
    (hW : ∀ i, LiftsOver G p H (support (ρ i))) (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) (h0 : ∀ x, H (0, x) = p (f x)) :
    ∃ Φ : C(I × X, E), (∀ (g : G) t x, Φ (t, g • x) = g • Φ (t, x)) ∧ (∀ z, p (Φ z) = H z) ∧
      ∀ x, Φ (0, x) = f x := by
  classical
  obtain ⟨J, V, ν, m, a, -, -, -, hνV, -, hνi, hseg⟩ :=
    exists_invariant_numerable_tube_refinement (Γ := G) ρ (fun i => support (ρ i))
      (fun _ => Subset.rfl) hρ 0
  -- a countable partition of unity `μ` whose `n`-th function is supported in disjoint open sets
  let μ := (rankPartition ν).shrink
  have hμi (n : ℕ) (g : G) (x : X) : μ n (g • x) = μ n x := by
    have h (k : ℕ) : rankPartition ν k (g • x) = rankPartition ν k x :=
      rankPartition_apply_eq (fun j => hνi j g x) k
    simp only [μ, PartitionOfUnity.shrink_apply, h]
  let τ : ℕ → C(X, I) := fun n =>
    ⟨fun x => projIcc 0 1 zero_le_one (∑ j ∈ Finset.range n, μ j x),
      continuous_projIcc.comp (by fun_prop)⟩
  have hτi (n : ℕ) (g : G) (x : X) : τ n (g • x) = τ n x := by
    change projIcc 0 1 zero_le_one _ = projIcc 0 1 zero_le_one _
    simp only [hμi]
  have hτs (n : ℕ) (x : X) : τ n x ≤ τ (n + 1) x := by
    refine monotone_projIcc zero_le_one ?_
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (μ.nonneg n x)
  have hτe (n : ℕ) (x : X) (h : μ n x = 0) : τ n x = τ (n + 1) x := by
    change projIcc 0 1 zero_le_one _ = projIcc 0 1 zero_le_one _
    rw [Finset.sum_range_succ, h, add_zero]
  have step (n : ℕ) : LiftsAdvance G p f H (τ n) (τ (n + 1)) := by
    let κ := {S : Finset J // S.card = n ∧ S.Nonempty}
    refine liftsAdvance_of_disjoint (V := fun S : κ => support (rankFun ν S.1))
      (fun S => (rankFun ν S.1).continuous.isOpen_support) (fun S T x hS hT => ?_)
      (fun S g x hx => ?_) (τ n) (τ (n + 1)) (hτi n) (hτi (n + 1)) (hτs n) ?_
      fun S θ hθi hθ hcl => ?_
    · exact Subtype.ext (eq_of_card_eq_of_rankSet ν (S.2.1.trans T.2.1.symm)
        ⟨x, support_rankFun_subset ν _ hS, support_rankFun_subset ν _ hT⟩)
    · rw [mem_support, rankFun_apply_eq (fun j => hνi j g x)]
      exact hx
    · intro x hx
      have h1 : x ∈ tsupport (μ n) := by
        refine closure_mono (fun y hy => ?_) hx
        exact fun h => (hy : τ n y < τ (n + 1) y).ne (hτe n y h)
      have h2 := (rankPartition ν).tsupport_shrink_subset_support n h1
      obtain ⟨S, hS, hSx⟩ := exists_rankFun_ne_zero_of_rankPartition_ne_zero ν h2
      have h3 := (rankFun_pos_iff ν).1 ((rankFun_nonneg ν S x).lt_of_ne' hSx)
      exact mem_iUnion.2 ⟨⟨S, hS, h3.1⟩, hSx⟩
    · obtain ⟨j, hj⟩ := S.2.2
      refine liftsAdvance_of_segments hW (fun i => (ρ i).continuous.isOpen_support)
        (fun i g x t h => ?_) (τ n) θ (hτi n) hθi hθ (m j) (a j) fun x hx k t ht => ?_
      · rw [mem_support, hρ]
        exact h
      · refine hseg j k ⟨hνV j (subset_closure ?_), ht⟩
        exact (pos_of_rankFun_ne_zero ν (hcl hx) hj).ne'
  -- the sequence of partial lifts
  let P (n : ℕ) (L : C(I × X, E)) : Prop := IsLiftUpTo G p f H (τ n) L
  have hτ0 (x : X) : τ 0 x = 0 := projIcc_of_le_left zero_le_one (by simp)
  have hP0 : P 0 ⟨fun z => f z.2, by fun_prop⟩ :=
    { map_smul := fun g _ x => hfe g x
      proj_eq := fun t x => by rw [hτ0, min_eq_right unitInterval.nonneg', h0]; rfl
      zero_eq := fun _ => rfl
      const := fun _ _ _ => rfl }
  have step' (n : ℕ) (L : {L // P n L}) : ∃ L' : {L // P (n + 1) L},
      ∀ t x, τ n x = τ (n + 1) x → L'.1 (t, x) = L.1 (t, x) := by
    obtain ⟨L', h, h'⟩ := step n L.1 L.2
    exact ⟨⟨L', h⟩, h'⟩
  choose next hnext using step'
  let L : ∀ n, {L // P n L} := fun n => Nat.rec ⟨_, hP0⟩ (fun n L => next n L) n
  have hL (n : ℕ) (t : I) (x : X) (h : μ n x = 0) : (L (n + 1)).1 (t, x) = (L n).1 (t, x) :=
    hnext n (L n) t x (hτe n x h)
  have tail (x : X) : ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, μ n y = 0 := by
    obtain ⟨S, hS⟩ := μ.locallyFinite.exists_finset_support x
    refine ⟨S.sup id + 1, ?_⟩
    filter_upwards [hS] with y hy n hn
    by_contra h
    exact (Nat.not_succ_le_self _)
      (hn.trans (show n ≤ S.sup id from Finset.le_sup (f := id) (hy h)))
  choose N hN using tail
  have stable (t : I) (x : X) (M n : ℕ) (hM : ∀ n ≥ M, μ n x = 0) (hn : M ≤ n) :
      (L n).1 (t, x) = (L M).1 (t, x) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hL n t x (hM n hn), ih]
  have hN' (x : X) : ∀ n ≥ N x, μ n x = 0 := (hN x).self_of_nhds
  let Φ : I × X → E := fun z => (L (N z.2)).1 z
  have hΦ (t : I) (x : X) (M : ℕ) (hM : ∀ n ≥ M, μ n x = 0) : Φ (t, x) = (L M).1 (t, x) := by
    rw [← stable t x M (max M (N x)) hM (le_max_left _ _)]
    exact (stable t x (N x) _ (hN' x) (le_max_right _ _)).symm
  have hΦc : Continuous Φ := by
    refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    refine ((L (N x)).1.continuous.continuousAt (x := (t, x))).congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually (hN x)] with z hz
    exact (hΦ z.1 z.2 _ hz).symm
  refine ⟨⟨Φ, hΦc⟩, fun g t x => ?_, fun ⟨t, x⟩ => ?_, fun x => (L (N x)).2.zero_eq x⟩
  · change Φ (t, g • x) = g • Φ (t, x)
    rw [hΦ t (g • x) (N x) fun n hn => by rw [hμi, hN' x n hn]]
    exact (L (N x)).2.map_smul g t x
  · change p ((L (N x)).1 (t, x)) = _
    have hsum : τ (N x) x = 1 := by
      refine projIcc_of_right_le zero_le_one (Eq.ge ?_)
      rw [← μ.sum_eq_one (mem_univ x)]
      refine (finsum_eq_sum_of_support_subset _ fun n hn => ?_).symm
      rw [Finset.coe_range, mem_Iio]
      by_contra h
      exact hn (hN' x n (not_lt.1 h))
    rw [(L (N x)).2.proj_eq, hsum, min_eq_left unitInterval.le_one']

end TopComb
