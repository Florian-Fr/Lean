module

public import TopComb.Index.PFoldPoints
public import TopComb.Connectivity.IJoin
public import TopComb.Simplicial.VertexComponents
public import TopComb.Tverberg.Tverberg

@[expose] public section

/-!
# Many Tverberg partitions

Theorem 6.5.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (after Vučić and Živaljević): for a
prime `p` and a map `f : σ^N → ℝ^d`, `N = (d + 1)(p - 1)`, there are at least
`(1/(p-1)!) (p/2)^{N/2}` unordered `p`-tuples of disjoint faces whose images meet.

Rows `Fin (N + 1)` (the vertices of `σ^N`) and copies `ℤ/p`: a map `s : Fin (N + 1) → ℤ/p` is a
maximal face of `(σ^N)^{*p}_{Δ(2)}`, the ordered partition `Fᵢ = s⁻¹(i)`; it is *good*
(`ManyTverberg.IsGood`) when `⋂ᵢ f(Fᵢ) ≠ ∅`. For `p` odd, `N = 2M`; the rows `2m, 2m + 1`
(`m < M`) are paired, and the last row `2M` is alone. A choice `c` of two-element sets
`c m ⊆ ℤ/p` gives the invariant cycles `Cₘ` (edges `{(2m, g), (2m + 1, g a)}`, `a ∈ c m`) and the
complex `L_c = C₀ * ⋯ * C_{M-1} * D` (`ManyTverberg.joinCx`, with the discrete `D` on the last
row, doubled to keep one vertex type), which maps equivariantly into `(σ^N)^{*p}_{Δ(2)}`
(`ManyTverberg.rowMap`). The cycles are connected (`ManyTverberg.isConnBelow_cycleCx`), so
`L_c` is `(N - 1)`-connected and `ind_{ℤ/p} L_c ≥ N`; the test map of Theorem 6.7.1 gives a good
maximal face `s` with `s(2m + 1) ∈ s(2m) c m` for all `m` (`ManyTverberg.exists_good_inL`), and its
`p` translates are good as well. Each `s` lies in `L_c` for exactly `(p - 1)^M` choices `c`, out
of `C(p, 2)^M`; double counting gives at least `p (p/2)^M` good `s`
(`ManyTverberg.le_card_good`), and each unordered partition comes from at most `p!` of them
(`ManyTverberg.many_tverberg_partitions`). For `p = 2` the bound is `1`, the topological Radon
theorem.

## References

* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Section 6.5.
* A. Vučić, R. T. Živaljević, *Note on a conjecture of Sierksma*, Discrete Comput. Geom. 9
  (1993), 339–349.
-/

noncomputable section

open Finset AbstractSimplicialComplex TopologicalSpace

namespace TopComb.ManyTverberg

/-- The copies `ℤ/p`. -/
abbrev Cp (p : ℕ) : Type := Multiplicative (ZMod p)

/-- The vertices `⟨b, g⟩` of a pair of rows: row `b ∈ {0, 1}` of the pair, copy `g`. -/
abbrev RowPair (p : ℕ) : Type := Σ _ : Fin 2, Cp p

variable {p : ℕ}

/-! ### The invariant cycles -/

section Cycle

/-- The edge `{(0, g), (1, g a)}`. -/
def edge (g a : Cp p) : Finset (RowPair p) := {⟨0, g⟩, ⟨1, g * a⟩}

theorem edge_map_smul (k g a : Cp p) :
    (edge g a).map ⟨(k • ·), MulAction.injective k⟩ = edge (k * g) a := by
  simp [edge, Finset.map_insert, Sigma.smul_mk, mul_assoc]

/-- The cycle with offsets `c`: the faces contained in an edge `{(0, g), (1, g a)}`, `a ∈ c`. -/
def cycleCx (c : Finset (Cp p)) (hc : c.Nonempty) : AbstractSimplicialComplex (RowPair p) where
  faces := {σ | σ.Nonempty ∧ ∃ g, ∃ a ∈ c, σ ⊆ edge g a}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, g, a, ha, hσ⟩
    exact ⟨hne, fun τ hτσ hτ => ⟨hτ, g, a, ha, hτσ.trans hσ⟩⟩
  singleton_mem v := by
    obtain ⟨a, ha⟩ := hc
    obtain ⟨b, g⟩ := v
    refine ⟨singleton_nonempty _, ?_⟩
    fin_cases b
    · exact ⟨g, a, ha, by simp [edge]⟩
    · exact ⟨g * a⁻¹, a, ha, by simp [edge]⟩

theorem mem_cycleCx {c : Finset (Cp p)} {hc : c.Nonempty} {σ : Finset (RowPair p)} :
    σ ∈ cycleCx c hc ↔ σ.Nonempty ∧ ∃ g, ∃ a ∈ c, σ ⊆ edge g a := Iff.rfl

instance (c : Finset (Cp p)) (hc : c.Nonempty) : (cycleCx c hc).IsSimplicialAction (Cp p) where
  smul_mem k σ hσ := by
    obtain ⟨hne, g, a, ha, hσ⟩ := hσ
    refine ⟨hne.map, k * g, a, ha, ?_⟩
    rw [← edge_map_smul]
    exact Finset.map_subset_map.mpr hσ

/-- Two vertices of an edge in the same row are equal. -/
theorem eq_of_mem_edge {g a : Cp p} {b b' : Fin 2} {h h' : Cp p}
    (hx : (⟨b, h⟩ : RowPair p) ∈ edge g a) (hy : (⟨b', h'⟩ : RowPair p) ∈ edge g a)
    (hb : b = b') : h = h' := by
  subst hb
  simp only [edge, mem_insert, mem_singleton, Sigma.mk.injEq] at hx hy
  rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> rcases hy with ⟨hb, hy⟩ | ⟨hb, hy⟩ <;>
    first
    | exact (eq_of_heq hx).trans (eq_of_heq hy).symm
    | exact absurd hb (by decide)

variable [Fact p.Prime]

/-- For a prime `p`, the cycle with two distinct offsets is connected. -/
theorem isConnBelow_cycleCx {c : Finset (Cp p)} (hc : c.card = 2) :
    IsConnBelow 1 (cycleCx c (card_pos.mp (by omega))).Realization := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
  set K := cycleCx {a, b} (card_pos.mp (by omega))
  have hadj (g e : Cp p) (he : e ∈ ({a, b} : Finset (Cp p))) :
      VertexComponents.ofVertex K (⟨0, g⟩ : RowPair p) =
        VertexComponents.ofVertex K (⟨1, g * e⟩ : RowPair p) :=
    Quot.sound ⟨by simp, g, e, he, by simp [edge]⟩
  have hstep (g : Cp p) : VertexComponents.ofVertex K (⟨0, g⟩ : RowPair p) =
      VertexComponents.ofVertex K (⟨0, g * (a * b⁻¹)⟩ : RowPair p) := by
    rw [hadj g a (by simp), hadj (g * (a * b⁻¹)) b (by simp)]
    congr 2
    group
  have hpow (n : ℕ) : VertexComponents.ofVertex K (⟨0, 1⟩ : RowPair p) =
      VertexComponents.ofVertex K (⟨0, (a * b⁻¹) ^ n⟩ : RowPair p) := by
    induction n with
    | zero => rw [pow_zero]
    | succ n ih => rw [ih, hstep, pow_succ]
  have hu : a * b⁻¹ ≠ 1 := fun h => hab (mul_inv_eq_one.mp h)
  have hcard : Nat.card (Cp p) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have h0 (g : Cp p) : VertexComponents.ofVertex K (⟨0, 1⟩ : RowPair p) =
      VertexComponents.ofVertex K (⟨0, g⟩ : RowPair p) := by
    have hg : g ∈ Subgroup.zpowers (a * b⁻¹) := mem_zpowers_of_prime_card hcard hu
    rw [← mem_powers_iff_mem_zpowers] at hg
    obtain ⟨n, rfl⟩ := hg
    exact hpow n
  have hall (v : RowPair p) : VertexComponents.ofVertex K (⟨0, 1⟩ : RowPair p) =
      VertexComponents.ofVertex K v := by
    obtain ⟨β, g⟩ := v
    fin_cases β
    · exact h0 g
    · rw [h0 (g * a⁻¹), hadj (g * a⁻¹) a (by simp)]
      simp
  exact isConnBelow_one_of_connected_graph K fun v w =>
    (hall v).symm.trans (hall w)

end Cycle

/-! ### The complexes `L_c` and their map to `(σ^N)^{*p}_{Δ(2)}` -/

section JoinCx

variable {M : ℕ}

/-- `x ∈ g • s` iff `g⁻¹ • x ∈ s`. -/
theorem mem_map_smul_iff {G α : Type*} [Group G] [MulAction G α] (g : G) (s : Finset α) (x : α) :
    x ∈ s.map ⟨(g • ·), MulAction.injective g⟩ ↔ g⁻¹ • x ∈ s := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

/-- The factors of `L_c`: the cycles `Cₘ` for `m < M`, and the discrete complex for the last row. -/
def factor (c : Fin M → Finset (Cp p)) (hc : ∀ m, (c m).card = 2) :
    Fin (M + 1) → AbstractSimplicialComplex (RowPair p) :=
  Fin.lastCases ⊥ fun m => cycleCx (c m) (card_pos.mp (by rw [hc m]; omega))

variable (c : Fin M → Finset (Cp p)) (hc : ∀ m, (c m).card = 2)

@[simp] theorem factor_castSucc (m : Fin M) :
    factor c hc m.castSucc = cycleCx (c m) (card_pos.mp (by rw [hc m]; omega)) := by
  simp [factor]

@[simp] theorem factor_last : factor c hc (Fin.last M) = ⊥ := by
  simp [factor]

theorem factor_smul_mem (i : Fin (M + 1)) (k : Cp p) {σ : Finset (RowPair p)}
    (hσ : σ ∈ factor c hc i) : σ.map ⟨(k • ·), MulAction.injective k⟩ ∈ factor c hc i := by
  induction i using Fin.lastCases with
  | last =>
    rw [factor_last] at hσ ⊢
    obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    exact TauCeti.AbstractSimplicialComplex.mem_bot.mpr ⟨k • v, by simp⟩
  | cast m =>
    rw [factor_castSucc] at hσ ⊢
    exact IsSimplicialAction.smul_mem k hσ

/-- `L_c = C₀ * ⋯ * C_{M-1} * D`. -/
def joinCx : AbstractSimplicialComplex (Σ _ : Fin (M + 1), RowPair p) := iJoin (factor c hc)

theorem fiber_map_smul (k : Cp p) (σ : Finset (Σ _ : Fin (M + 1), RowPair p)) (i : Fin (M + 1)) :
    fiber (σ.map ⟨(k • ·), MulAction.injective k⟩) i =
      (fiber σ i).map ⟨(k • ·), MulAction.injective k⟩ := by
  ext ⟨b, g⟩
  rw [mem_fiber, mem_map_smul_iff, mem_map_smul_iff, mem_fiber]
  rfl

instance : (joinCx c hc).IsSimplicialAction (Cp p) where
  smul_mem k σ hσ := by
    obtain ⟨hne, hf⟩ := mem_iJoin_iff.mp hσ
    refine mem_iJoin_iff.mpr ⟨hne.map, fun i => ?_⟩
    rw [fiber_map_smul]
    rcases hf i with h | h
    · left
      rw [h, map_empty]
    · exact Or.inr (factor_smul_mem c hc i k h)

theorem fiber_mem {σ : Finset (Σ _ : Fin (M + 1), RowPair p)} (hσ : σ ∈ joinCx c hc)
    {x : Σ _ : Fin (M + 1), RowPair p} (hx : x ∈ σ) : fiber σ x.1 ∈ factor c hc x.1 :=
  ((mem_iJoin_iff.mp hσ).2 x.1).resolve_left
    (Finset.ne_empty_of_mem (a := x.2) (mem_fiber.mpr hx))

variable [Fact p.Prime]

/-- `L_c` is `(2M - 1)`-connected. -/
theorem isConnBelow_joinCx : IsConnBelow (2 * M) (joinCx c hc).Realization := by
  have h := isConnBelow_iJoin (factor c hc) (Fin.lastCases 0 fun _ => 1) fun i => by
    induction i using Fin.lastCases with
    | last =>
      rw [factor_last, Fin.lastCases_last, isConnBelow_zero]
      exact ⟨(⊥ : AbstractSimplicialComplex (RowPair p)).vertex ⟨0, 1⟩⟩
    | cast m =>
      rw [factor_castSucc, Fin.lastCases_castSucc]
      exact isConnBelow_cycleCx (hc m)
  rw [Fin.sum_univ_castSucc] at h
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, add_zero] at h
  rwa [two_mul]

/-- The row of the vertex `b` of the pair `i` (`i = M`: the last row). -/
def row (i : Fin (M + 1)) (b : Fin 2) : Fin (2 * M + 1) :=
  ⟨if (i : ℕ) < M then 2 * i + b else 2 * M, by
    have := b.isLt
    split_ifs <;> omega⟩

theorem row_castSucc (m : Fin M) (b : Fin 2) : (row m.castSucc b : ℕ) = 2 * m + b := by
  simp [row]

theorem row_last (b : Fin 2) : (row (Fin.last M) b : ℕ) = 2 * M := by
  simp [row]

/-- The vertex map `L_c → (σ^{2M})^{*p}_{Δ(2)}`. -/
def vtx (x : Σ _ : Fin (M + 1), RowPair p) : Σ _ : Fin (2 * M + 1), Cp p :=
  ⟨row x.1 x.2.1, x.2.2⟩

omit [Fact p.Prime] in
/-- Two vertices of a face of `L_c` in the same row are equal. -/
theorem eq_of_row_eq {σ : Finset (Σ _ : Fin (M + 1), RowPair p)} (hσ : σ ∈ joinCx c hc)
    {x y : Σ _ : Fin (M + 1), RowPair p} (hx : x ∈ σ) (hy : y ∈ σ)
    (h : row x.1 x.2.1 = row y.1 y.2.1) : x = y := by
  obtain ⟨i, b, g⟩ := x
  obtain ⟨j, b', g'⟩ := y
  have hfx := fiber_mem c hc hσ hx
  have hfy := fiber_mem c hc hσ hy
  have hrow := congrArg Fin.val h
  have hb := b.isLt
  have hb' := b'.isLt
  rcases Fin.eq_castSucc_or_eq_last i with ⟨m, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨m', rfl⟩ | rfl
  · simp only [row_castSucc] at hrow
    have hm : m = m' := Fin.ext (by omega)
    have hbb : b = b' := Fin.ext (by omega)
    subst hm hbb
    simp only [factor_castSucc] at hfx
    obtain ⟨-, g₀, a, -, hsub⟩ := hfx
    have := eq_of_mem_edge (hsub (mem_fiber.mpr hx)) (hsub (mem_fiber.mpr hy)) rfl
    rw [this]
  · simp only [row_castSucc, row_last] at hrow
    have := m.isLt
    omega
  · simp only [row_castSucc, row_last] at hrow
    have := m'.isLt
    omega
  · simp only [factor_last] at hfx
    obtain ⟨v, hv⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hfx
    have h1 : (⟨b, g⟩ : RowPair p) = v := by
      have := mem_fiber.mpr hx
      rw [hv] at this
      exact mem_singleton.mp this
    have h2 : (⟨b', g'⟩ : RowPair p) = v := by
      have := mem_fiber.mpr hy
      rw [hv] at this
      exact mem_singleton.mp this
    rw [h1.trans h2.symm]

/-- `L_c → (σ^{2M})^{*p}_{Δ(2)}` as a simplicial map: the vertex `(b, g)` of the pair `m` goes to
row `2m + b`, copy `g`; the last factor goes to row `2M`. -/
def rowMap : PreAbstractSimplicialComplex.SimplicialMap (joinCx c hc).toPreAbstractSimplicialComplex
    (PFoldDeletedJoin.deletedJoinTwo (Cp p)
      (⊤ : AbstractSimplicialComplex (Fin (2 * M + 1)))).toPreAbstractSimplicialComplex where
  toFun := vtx
  map_face' := fun σ hσ => by
    classical
    rw [mem_toPreAbstractSimplicialComplex] at hσ ⊢
    refine ⟨hσ.1.image _, ?_, fun i hi => TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hi⟩
    intro u hu w hw huw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    rw [eq_of_row_eq c hc hσ hx hy huw]

end JoinCx

/-! ### Good maximal faces -/

section Good

variable {M d : ℕ}

/-- A maximal face `s` of `(σ^N)^{*p}_{Δ(2)}` (row `v` in copy `s v`) is good when the images of
the faces `Fᵢ = s⁻¹(i)` meet. -/
def IsGood {N : ℕ} (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (s : Fin (N + 1) → Cp p) : Prop :=
  (⋂ i : Cp p, f '' face (univ.filter fun v => s v = i)).Nonempty

/-- `s` is a maximal face of `L_c`: `s(2m + 1) ∈ s(2m) c m` for every pair `m`. -/
def InL (c : Fin M → Finset (Cp p)) (s : Fin (2 * M + 1) → Cp p) : Prop :=
  ∀ m : Fin M, (s ⟨2 * m, by omega⟩)⁻¹ * s ⟨2 * m + 1, by omega⟩ ∈ c m

/-- The pair `⌊v/2⌋` of a row `v < 2M`. -/
def half (v : Fin (2 * M + 1)) (h : (v : ℕ) < 2 * M) : Fin M := ⟨v / 2, by omega⟩

theorem half_row (m : Fin M) (b : Fin 2) (h : (row m.castSucc b : ℕ) < 2 * M) :
    half (row m.castSucc b) h = m :=
  Fin.ext (by simp only [half, row_castSucc]; have := b.isLt; omega)

variable [Fact p.Prime]

/-- **A good maximal face in `L_c`** (proof of Theorem 6.5.1): as `L_c` is `(N - 1)`-connected,
`ind_{ℤ/p} L_c ≥ N = (d + 1)(p - 1)`, and the test map of Theorem 6.7.1 on `L_c` gives a point of
`(σ^N)^{*p}_{Δ(2)}` whose `p` normalized slices have the same image; a maximal face of `L_c`
containing its support is good. -/
theorem exists_good_inL (hN : (d + 1) * (p - 1) = 2 * M) (c : Fin M → Finset (Cp p))
    (hc : ∀ m, (c m).card = 2) (f : (Fin (2 * M + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex (2 * M))) : ∃ s, IsGood f s ∧ InL c s := by
  classical
  have : Nontrivial (Cp p) :=
    inferInstanceAs (Nontrivial (ZMod p))
  let _ := (joinCx c hc).realizationMulAction (Cp p)
  have := (joinCx c hc).continuousConstSMul_realization (Cp p)
  set L₀ := PFoldDeletedJoin.deletedJoinTwo (Cp p)
    (⊤ : AbstractSimplicialComplex (Fin (2 * M + 1)))
  let _ := L₀.realizationMulAction (Cp p)
  set R := (rowMap c hc).realizationMap
  have hR (k : Cp p) (x : (joinCx c hc).Realization) : R (k • x) = k • R x :=
    SimplicialJoin.realizationMap_smul _ _ (rowMap c hc) (fun _ _ => rfl) k x
  have hidx : (((d + 1) * (p - 1) : ℕ) : WithBot ℕ∞) ≤
      GIndex.gIndex (Cp p) (joinCx c hc).Realization := by
    rw [hN]
    exact GIndex.natCast_le_gIndex_of_isConnBelow (isConnBelow_joinCx c hc)
  let z : (joinCx c hc).Realization → Cp p → Fin (2 * M + 1) → ℝ := fun x i v => (R x).1 ⟨v, i⟩
  obtain ⟨x, hx⟩ := PFoldPoints.exists_testCoord_eq hidx z
    (fun i => continuous_pi fun v =>
      (continuous_apply _).comp ((continuous_realization_coe _).comp R.continuous))
    (fun x i v => Realization.nonneg _ (R x) _)
    (fun x => by
      have h := SimplicialJoin.sum_coords _ (R x)
      rw [Fintype.sum_sigma, sum_comm] at h
      exact h)
    (fun k x i => funext fun v => by
      change (R (k • x)).1 ⟨v, i⟩ = (R x).1 ⟨v, k⁻¹ * i⟩
      rw [hR]
      exact SimplicialJoin.realization_smul_apply _ k (R x) _)
    (isCompact_Simplex (2 * M))
    (fun x i hi => ⟨fun v => mul_nonneg (inv_nonneg.mpr hi.le) (Realization.nonneg _ (R x) _),
      by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]; exact inv_mul_cancel₀ hi.ne'⟩) hf
  -- The support of the point and its vertices.
  set τ := x.1.support
  have hτ : τ ∈ joinCx c hc := (joinCx c hc).support_mem x
  have hsupp (v : Fin (2 * M + 1)) (i : Cp p) (hv : z x i v ≠ 0) :
      ∃ y ∈ τ, vtx y = (⟨v, i⟩ : Σ _ : Fin (2 * M + 1), Cp p) := by
    have hmem : (⟨v, i⟩ : Σ _ : Fin (2 * M + 1), Cp p) ∈ (R x).1.support :=
      Finsupp.mem_support_iff.mpr hv
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val] at hmem
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
    exact ⟨y, hy, he⟩
  -- A maximal face of `L_c` containing the support.
  have hm (m : Fin M) : ∃ g a, a ∈ c m ∧ fiber τ m.castSucc ⊆ edge g a := by
    by_cases he : fiber τ m.castSucc = ∅
    · obtain ⟨a, ha⟩ := card_pos.mp (by rw [hc m]; omega : 0 < (c m).card)
      exact ⟨1, a, ha, by rw [he]; exact empty_subset _⟩
    · have h := ((mem_iJoin_iff.mp hτ).2 m.castSucc).resolve_left he
      rw [factor_castSucc] at h
      obtain ⟨-, g, a, ha, hs⟩ := h
      exact ⟨g, a, ha, hs⟩
  choose g a ha hsub using hm
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Cp p, ∀ b h, (⟨b, h⟩ : RowPair p) ∈ fiber τ (Fin.last M) → h = g₀ := by
    by_cases he : fiber τ (Fin.last M) = ∅
    · exact ⟨1, fun b h hh => by rw [he] at hh; simp at hh⟩
    · have h := ((mem_iJoin_iff.mp hτ).2 (Fin.last M)).resolve_left he
      rw [factor_last] at h
      obtain ⟨w, hw⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp h
      exact ⟨w.2, fun b h hh => by rw [hw, mem_singleton] at hh; subst hh; rfl⟩
  let s : Fin (2 * M + 1) → Cp p := fun v =>
    if h : (v : ℕ) < 2 * M then
      (if (v : ℕ) % 2 = 0 then g (half v h) else g (half v h) * a (half v h))
    else g₀
  have hs0 (m : Fin M) : s (row m.castSucc 0) = g m := by
    have hlt : (row m.castSucc 0 : ℕ) < 2 * M := by
      rw [row_castSucc]; have := m.isLt; simp
    have hmod : (row m.castSucc 0 : ℕ) % 2 = 0 := by rw [row_castSucc]; simp
    simp only [s, hlt, hmod, ↓reduceDIte, ↓reduceIte]
    rw [half_row]
  have hs1 (m : Fin M) : s (row m.castSucc 1) = g m * a m := by
    have hlt : (row m.castSucc 1 : ℕ) < 2 * M := by
      rw [row_castSucc]; have := m.isLt; simp; omega
    have hmod : ¬ ((row m.castSucc 1 : ℕ) % 2 = 0) := by rw [row_castSucc]; simp
    simp only [s, hlt, hmod, ↓reduceDIte, ↓reduceIte]
    rw [half_row]
  have key (y : Σ _ : Fin (M + 1), RowPair p) (hy : y ∈ τ) : s (vtx y).1 = (vtx y).2 := by
    obtain ⟨i, b, h⟩ := y
    have hf' := mem_fiber.mpr hy
    rcases Fin.eq_castSucc_or_eq_last i with ⟨m, rfl⟩ | rfl
    · change s (row m.castSucc b) = h
      have hmem := hsub m hf'
      by_cases hb0 : b = 0
      · subst hb0
        rw [hs0]
        exact eq_of_mem_edge (by simp [edge]) hmem rfl
      · have hb1 : b = 1 := by have := b.isLt; omega
        subst hb1
        rw [hs1]
        exact eq_of_mem_edge (by simp [edge]) hmem rfl
    · change s (row (Fin.last M) b) = h
      have hnlt : ¬ (row (Fin.last M) b : ℕ) < 2 * M := by rw [row_last]; omega
      simp only [s, hnlt, ↓reduceDIte]
      exact (hg₀ b h hf').symm
  refine ⟨s, ⟨f ((PFoldPoints.wt (z x 1))⁻¹ • z x 1), Set.mem_iInter.mpr fun i =>
    ⟨(PFoldPoints.wt (z x i))⁻¹ • z x i, ⟨⟨fun v => mul_nonneg (inv_nonneg.mpr (hx i).1.le)
      (Realization.nonneg _ (R x) _), by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]; exact inv_mul_cancel₀ (hx i).1.ne'⟩,
      fun v hv => ?_⟩, (hx i).2⟩⟩, fun m => ?_⟩
  · have hz : z x i v ≠ 0 := by
      intro h0
      exact (mem_supp.mp hv) (by simp [h0])
    obtain ⟨y, hy, he⟩ := hsupp v i hz
    have := key y hy
    rw [he] at this
    exact mem_filter.mpr ⟨mem_univ _, this⟩
  · have h0 : (⟨2 * m, by omega⟩ : Fin (2 * M + 1)) = row m.castSucc 0 :=
      Fin.ext (by rw [row_castSucc]; simp)
    have h1 : (⟨2 * m + 1, by omega⟩ : Fin (2 * M + 1)) = row m.castSucc 1 :=
      Fin.ext (by rw [row_castSucc]; simp)
    rw [h0, h1, hs0, hs1, inv_mul_cancel_left]
    exact ha m

/-- The translates of a good maximal face are good. -/
theorem IsGood.mul {N : ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {s : Fin (N + 1) → Cp p}
    (hs : IsGood f s) (k : Cp p) : IsGood f fun v => k * s v := by
  obtain ⟨y, hy⟩ := hs
  refine ⟨y, Set.mem_iInter.mpr fun i => ?_⟩
  have := Set.mem_iInter.mp hy (k⁻¹ * i)
  have hF : (univ.filter fun v => k * s v = i) = univ.filter fun v => s v = k⁻¹ * i := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro rfl; group
    · rintro h; rw [h]; group
  rwa [hF]

theorem InL.mul {c : Fin M → Finset (Cp p)} {s : Fin (2 * M + 1) → Cp p} (hs : InL c s)
    (k : Cp p) : InL c fun v => k * s v := fun m => by
  have := hs m
  rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

open Classical in
/-- Every `L_c` contains at least `p` good maximal faces: a good one and its translates. -/
theorem le_card_good_inL (hN : (d + 1) * (p - 1) = 2 * M) (c : Fin M → Finset (Cp p))
    (hc : ∀ m, (c m).card = 2) (f : (Fin (2 * M + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex (2 * M))) :
    p ≤ (univ.filter fun s : Fin (2 * M + 1) → Cp p => IsGood f s ∧ InL c s).card := by
  classical
  obtain ⟨s, hgood, hin⟩ := exists_good_inL hN c hc f hf
  have hinj : Function.Injective fun k : Cp p => fun v => k * s v := fun k k' h =>
    mul_right_cancel (congrFun h 0)
  calc p = (univ : Finset (Cp p)).card := by rw [card_univ, Fintype.card_multiplicative, ZMod.card]
    _ = (univ.image fun k : Cp p => fun v => k * s v).card := (card_image_of_injective _ hinj).symm
    _ ≤ _ := card_le_card fun t ht => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ht
      exact mem_filter.mpr ⟨mem_univ _, hgood.mul k, hin.mul k⟩

end Good

/-! ### Counting -/

section Counting

variable {M d : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- The two-element subsets of `ℤ/p` containing `δ`: there are `p - 1` of them. -/
theorem card_pairs_mem [NeZero p] (δ : Cp p) :
    ((powersetCard 2 (univ : Finset (Cp p))).filter (δ ∈ ·)).card = p - 1 := by
  classical
  have h : (powersetCard 2 (univ : Finset (Cp p))).filter (δ ∈ ·) =
      (univ.erase δ).image fun e => ({δ, e} : Finset (Cp p)) := by
    ext t
    rw [mem_filter, mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨-, ht⟩, hδ⟩
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp ht
      rcases mem_insert.mp hδ with rfl | h
      · exact ⟨y, mem_erase.mpr ⟨hxy.symm, mem_univ _⟩, rfl⟩
      · rw [mem_singleton] at h
        subst h
        exact ⟨x, mem_erase.mpr ⟨hxy, mem_univ _⟩, pair_comm _ _⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨subset_univ _, card_pair (mem_erase.mp he).1.symm⟩, mem_insert_self _ _⟩
  rw [h, card_image_of_injOn, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_multiplicative, ZMod.card]
  intro e he e' he' hee
  have hee' : ({δ, e} : Finset (Cp p)) = {δ, e'} := hee
  have hmem : e ∈ ({δ, e'} : Finset (Cp p)) := by
    have : e ∈ ({δ, e} : Finset (Cp p)) := mem_insert_of_mem (mem_singleton_self e)
    rwa [hee'] at this
  rcases mem_insert.mp hmem with h | h
  · exact absurd h (mem_erase.mp he).1
  · exact mem_singleton.mp h

/-- The offset `s(2m)⁻¹ s(2m + 1)` of the pair `m`. -/
def offset (s : Fin (2 * M + 1) → Cp p) (m : Fin M) : Cp p :=
  (s ⟨2 * m, by omega⟩)⁻¹ * s ⟨2 * m + 1, by omega⟩

open Classical in
/-- **Double counting** (proof of Theorem 6.5.1): every choice `c` of `C(p, 2)^M` gives at least
`p` good maximal faces in `L_c`, and every maximal face lies in `L_c` for exactly `(p - 1)^M`
choices; so there are at least `p C(p, 2)^M / (p - 1)^M` good maximal faces. -/
theorem le_card_good (hN : (d + 1) * (p - 1) = 2 * M) (f : (Fin (2 * M + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex (2 * M))) :
    p * p.choose 2 ^ M ≤
      (univ.filter fun s : Fin (2 * M + 1) → Cp p => IsGood f s).card * (p - 1) ^ M := by
  set P2 := powersetCard 2 (univ : Finset (Cp p))
  set Ch := Fintype.piFinset fun _ : Fin M => P2
  set A := univ.filter fun s : Fin (2 * M + 1) → Cp p => IsGood f s
  have h1 : ∑ _c ∈ Ch, p ≤ ∑ c ∈ Ch, (A.filter (InL c)).card := by
    refine sum_le_sum fun c hc => ?_
    have hc' (m : Fin M) : (c m).card = 2 :=
      (mem_powersetCard.mp (Fintype.mem_piFinset.mp hc m)).2
    rw [filter_filter]
    exact le_card_good_inL hN c hc' f hf
  have h2 : ∑ c ∈ Ch, (A.filter (InL c)).card = ∑ s ∈ A, (Ch.filter fun c => InL c s).card := by
    simp only [card_filter]
    exact sum_comm
  have h3 (s : Fin (2 * M + 1) → Cp p) :
      (Ch.filter fun c => InL c s).card = (p - 1) ^ M := by
    have : Ch.filter (fun c => InL c s) =
        Fintype.piFinset fun m => P2.filter (offset s m ∈ ·) := by
      ext c
      rw [Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
      simp only [Finset.mem_filter]
      exact ⟨fun h m => ⟨h.1 m, h.2 m⟩, fun h => ⟨fun m => (h m).1, fun m => (h m).2⟩⟩
    rw [this, Fintype.card_piFinset, prod_congr rfl fun m _ => card_pairs_mem (offset s m),
      prod_const, card_univ, Fintype.card_fin]
  have hCh : Ch.card = p.choose 2 ^ M := by
    rw [Fintype.card_piFinset_const, card_powersetCard, card_univ, Fintype.card_multiplicative,
      ZMod.card]
  rw [h2, sum_congr rfl fun s _ => h3 s, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    hCh] at h1
  linarith

/-- The unordered `p`-tuples `{F₁, …, F_p}` of pairwise disjoint (nonempty) faces of `σ^N` whose
images under `f` meet. -/
def tverbergSets (p N : ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    Set (Finset (Finset (Fin (N + 1)))) :=
  {T | T.card = p ∧ (∀ F ∈ T, F.Nonempty) ∧
    (T : Set (Finset (Fin (N + 1)))).Pairwise Disjoint ∧ (⋂ F ∈ T, f '' face F).Nonempty}

open Classical in
/-- The parts `{s⁻¹(i)}` of a maximal face. -/
def parts {N : ℕ} (s : Fin (N + 1) → Cp p) : Finset (Finset (Fin (N + 1))) :=
  univ.image fun i => univ.filter fun v => s v = i

omit [Fact p.Prime] in
theorem part_nonempty_of_isGood {N : ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {s : Fin (N + 1) → Cp p} (hs : IsGood f s) (i : Cp p) :
    (univ.filter fun v => s v = i).Nonempty := by
  obtain ⟨y, hy⟩ := hs
  obtain ⟨x, hx, -⟩ := Set.mem_iInter.mp hy i
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex hx.1
  exact ⟨v, hx.2 hv⟩

omit [Fact p.Prime] in
theorem part_injective_of_isGood {N : ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {s : Fin (N + 1) → Cp p} (hs : IsGood f s) :
    Function.Injective fun i => univ.filter fun v => s v = i := by
  intro i j hij
  obtain ⟨v, hv⟩ := part_nonempty_of_isGood hs i
  have hv' := hv
  simp only at hij
  rw [hij] at hv'
  exact (mem_filter.mp hv).2.symm.trans (mem_filter.mp hv').2

theorem parts_mem {N : ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {s : Fin (N + 1) → Cp p}
    (hs : IsGood f s) : parts s ∈ tverbergSets p N f := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [parts, card_image_of_injective _ (part_injective_of_isGood hs), card_univ,
      Fintype.card_multiplicative, ZMod.card]
  · intro F hF
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hF
    exact part_nonempty_of_isGood hs i
  · intro F hF G hG hFG
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hF)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hG)
    refine disjoint_left.mpr fun v hvi hvj => hFG ?_
    rw [(mem_filter.mp hvi).2.symm.trans (mem_filter.mp hvj).2]
  · obtain ⟨y, hy⟩ := hs
    refine ⟨y, Set.mem_iInter₂.mpr fun F hF => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hF
    exact Set.mem_iInter.mp hy i

open Classical in
/-- Each unordered `p`-tuple comes from at most `p!` good maximal faces. -/
theorem card_good_le {N : ℕ} (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    (univ.filter fun s : Fin (N + 1) → Cp p => IsGood f s).card ≤
      p.factorial * (tverbergSets p N f).ncard := by
  set A := univ.filter fun s : Fin (N + 1) → Cp p => IsGood f s
  have hfib : ∀ T ∈ A.image parts, (A.filter fun s => parts s = T).card ≤ p.factorial := by
    intro T _
    let e : (A.filter fun s => parts s = T) → (Cp p ↪ T) := fun s =>
      ⟨fun i => ⟨univ.filter fun v => s.1 v = i, by
        have hs := (mem_filter.mp s.2).2
        have hm := Finset.mem_image_of_mem (fun i => univ.filter fun v => s.1 v = i) (mem_univ i)
        unfold parts at hs
        rw [hs] at hm
        exact hm⟩, fun i j hij =>
        part_injective_of_isGood (mem_filter.mp (mem_filter.mp s.2).1).2
          (congrArg Subtype.val hij)⟩
    have he : Function.Injective e := by
      intro s t hst
      apply Subtype.ext
      funext v
      have h : (univ.filter fun w => s.1 w = s.1 v) = univ.filter fun w => t.1 w = s.1 v :=
        congrArg (fun φ : Cp p ↪ T => (φ (s.1 v)).1) hst
      have hv : v ∈ univ.filter fun w => s.1 w = s.1 v := mem_filter.mpr ⟨mem_univ _, rfl⟩
      rw [h] at hv
      exact (mem_filter.mp hv).2.symm
    have hT : T.card = p := by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ‹T ∈ A.image parts›
      exact (parts_mem (mem_filter.mp hs).2).1
    calc (A.filter fun s => parts s = T).card
        = Fintype.card (A.filter fun s => parts s = T) := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (Cp p ↪ T) := Fintype.card_le_of_injective e he
      _ = p.factorial := by
        rw [Fintype.card_embedding_eq, Fintype.card_coe, hT, Fintype.card_multiplicative,
          ZMod.card, Nat.descFactorial_self]
  have hle := card_le_mul_card_image A p.factorial hfib
  have himg : (A.image parts).card ≤ (tverbergSets p N f).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun T hT => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hT)
      exact parts_mem (mem_filter.mp hs).2) (Set.toFinite _)
  exact hle.trans (Nat.mul_le_mul_left _ himg)

end Counting

/-! ### Theorem 6.5.1 -/

section Theorem651

variable {M d : ℕ}

/-- Theorem 6.5.1 for odd `p`, with `N = (d + 1)(p - 1) = 2M`. -/
theorem le_ncard_tverbergSets_of_eq [Fact p.Prime] (hN : (d + 1) * (p - 1) = 2 * M)
    (f : (Fin (2 * M + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex (2 * M))) :
    1 / ((p - 1).factorial : ℝ) * ((p : ℝ) / 2) ^ M ≤ (tverbergSets p (2 * M) f).ncard := by
  classical
  have hp2 := (Fact.out : p.Prime).two_le
  have h1 := le_card_good hN f hf
  have h2 := card_good_le (p := p) f
  set A := (univ.filter fun s : Fin (2 * M + 1) → Cp p => IsGood f s).card
  set T := (tverbergSets p (2 * M) f).ncard
  have h1' : (p : ℝ) * ((p : ℝ) * (p - 1) / 2) ^ M ≤ A * ((p : ℝ) - 1) ^ M := by
    have := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast [Nat.cast_choose_two, Nat.cast_sub (by omega : 1 ≤ p)] at this
    exact this
  have h2' : (A : ℝ) ≤ p * (p - 1).factorial * T := by
    have := (Nat.cast_le (α := ℝ)).mpr h2
    rw [← Nat.mul_factorial_pred (by omega : p ≠ 0)] at this
    push_cast at this
    exact this
  have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ M := pow_pos (by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith) M
  have h3 : (p : ℝ) * ((p : ℝ) / 2) ^ M ≤ A := by
    have heq : (p : ℝ) * ((p : ℝ) * (p - 1) / 2) ^ M =
        (p * ((p : ℝ) / 2) ^ M) * ((p : ℝ) - 1) ^ M := by
      rw [show (p : ℝ) * (p - 1) / 2 = ((p : ℝ) / 2) * (p - 1) by ring, mul_pow]
      ring
    rw [heq] at h1'
    exact le_of_mul_le_mul_right h1' hpos
  have hfac : (0 : ℝ) < (p - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hfac]
  have h4 : (p : ℝ) * ((p : ℝ) / 2) ^ M ≤ p * (T * (p - 1).factorial) := by
    calc (p : ℝ) * ((p : ℝ) / 2) ^ M ≤ A := h3
      _ ≤ p * (p - 1).factorial * T := h2'
      _ = p * (T * (p - 1).factorial) := by ring
  exact le_of_mul_le_mul_left h4 hp0

/-- **Many Tverberg partitions.** Theorem 6.5.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem*
(after Vučić and Živaljević): for a prime `p` and a map `f : σ^N → ℝ^d`, `N = (d + 1)(p - 1)`,
the number of unordered `p`-tuples `{F₁, …, F_p}` of disjoint faces of `σ^N` with
`f(F₁) ∩ ⋯ ∩ f(F_p) ≠ ∅` is at least `(1/(p - 1)!) (p/2)^{(d+1)(p-1)/2}`. -/
theorem many_tverberg_partitions (hp : p.Prime)
    (f : (Fin ((d + 1) * (p - 1) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex ((d + 1) * (p - 1)))) :
    1 / ((p - 1).factorial : ℝ) * ((p : ℝ) / 2) ^ ((((d + 1) * (p - 1) : ℕ) : ℝ) / 2) ≤
      (tverbergSets p ((d + 1) * (p - 1)) f).ncard := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have hlhs : 1 / ((2 - 1).factorial : ℝ) * (((2 : ℕ) : ℝ) / 2) ^
        ((((d + 1) * (2 - 1) : ℕ) : ℝ) / 2) = 1 := by norm_num
    rw [hlhs]
    obtain ⟨σ, hne, hdisj, y, hy⟩ := topological_tverberg' (r := 2) Nat.prime_two.isPrimePow
      (d := d) (Nat.mul_comm _ _) f hf
    have hinj : Function.Injective σ := fun i j hij => by
      by_contra hne'
      have := hdisj i j hne'
      rw [hij, disjoint_self, Finset.bot_eq_empty] at this
      exact (hne j).ne_empty this
    have hT : univ.image σ ∈ tverbergSets 2 ((d + 1) * (2 - 1)) f := by
      refine ⟨by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin], ?_, ?_, ?_⟩
      · intro F hF
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hF
        exact hne i
      · intro F hF G hG hFG
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hF)
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hG)
        exact hdisj i j fun h => hFG (by rw [h])
      · refine ⟨y, Set.mem_iInter₂.mpr fun F hF => ?_⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hF
        exact hy i
    have := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hT⟩
    exact_mod_cast this
  · obtain ⟨M, hM⟩ : ∃ M, (d + 1) * (p - 1) = 2 * M := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨(d + 1) * k, by rw [hk]; simp; ring⟩
    generalize hNdef : (d + 1) * (p - 1) = N at f hf ⊢
    obtain rfl : N = 2 * M := hNdef.symm.trans hM
    rw [show (((2 * M : ℕ) : ℝ) / 2) = (M : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact le_ncard_tverbergSets_of_eq hM f hf

end Theorem651

end TopComb.ManyTverberg
