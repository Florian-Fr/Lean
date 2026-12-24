module

public import TopComb.Tverberg.HellCountingTest

@[expose] public section

/-!
# Paired rows for Hell's counting theorem

The restrictions on a pair of rows are the edges of a bipartite Cayley graph. Its offsets
are a translate of a generating family containing the identity. Join all the pair graphs
and, when necessary, one discrete factor for the unpaired vertex. The reduced regular
representation test map produces a good labeling obeying every restriction.
-/

noncomputable section

open Finset AbstractSimplicialComplex TopologicalSpace

namespace TopComb.HellCounting

variable {G J : Type} [CommGroup G] [DecidableEq G]

/-- A generating family for the multiplicative monoid that contains the identity. -/
def Spans (a : J → G) : Prop :=
  (∃ j, a j = 1) ∧
  ∀ P : G → Prop, P 1 → (∀ x j, P x → P (x * a j)) → ∀ x, P x

/-- The two sides of one bipartite graph. -/
abbrev RowPair (G : Type) := Σ _ : Fin 2, G

/-- The pair with initial label `g` and offset `t`. -/
def edge (g t : G) : Finset (RowPair G) := {⟨0, g⟩, ⟨1, g * t⟩}

theorem edge_map_smul (k g t : G) :
    (edge g t).map ⟨(k • ·), MulAction.injective k⟩ = edge (k * g) t := by
  simp [edge, Finset.map_insert, Sigma.smul_mk, mul_assoc]

variable [Nonempty J] (a : J → G)

/-- Bipartite graph with edges from `g` to `g * (t * a j)`. -/
def graph (t : G) : AbstractSimplicialComplex (RowPair G) where
  faces := {σ | σ.Nonempty ∧ ∃ g j, σ ⊆ edge g (t * a j)}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, g, j, hσ⟩
    exact ⟨hne, fun τ hτσ hτ => ⟨hτ, g, j, hτσ.trans hσ⟩⟩
  singleton_mem v := by
    obtain ⟨b, g⟩ := v
    obtain ⟨j⟩ := ‹Nonempty J›
    refine ⟨singleton_nonempty _, ?_⟩
    fin_cases b
    · exact ⟨g, j, by simp [edge]⟩
    · exact ⟨g * (t * a j)⁻¹, j, by rw [edge, inv_mul_cancel_right]; simp⟩

instance (t : G) : (graph a t).IsSimplicialAction G where
  smul_mem k σ hσ := by
    obtain ⟨hne, g, j, hσ⟩ := hσ
    refine ⟨hne.map, k * g, j, ?_⟩
    rw [← edge_map_smul]
    exact Finset.map_subset_map.mpr hσ

theorem isConnBelow_graph [Finite G] (ha : Spans a) (t : G) :
    IsConnBelow 1 (graph a t).Realization := by
  obtain ⟨⟨j₀, hj₀⟩, hgen⟩ := ha
  set K := graph a t
  have hadj (g : G) (j : J) :
      VertexComponents.ofVertex K (⟨0, g⟩ : RowPair G) =
        VertexComponents.ofVertex K (⟨1, g * (t * a j)⟩ : RowPair G) :=
    Quot.sound ⟨by simp, g, j, by simp [edge]⟩
  have h0 : ∀ g : G, VertexComponents.ofVertex K (⟨0, 1⟩ : RowPair G) =
      VertexComponents.ofVertex K (⟨0, g⟩ : RowPair G) := by
    refine hgen (fun g => VertexComponents.ofVertex K (⟨0, 1⟩ : RowPair G) =
      VertexComponents.ofVertex K (⟨0, g⟩ : RowPair G)) rfl ?_
    intro g j hg
    rw [hg, hadj g j, hadj (g * a j) j₀, hj₀, mul_one, mul_assoc, mul_comm (a j)]
  have hall (v : RowPair G) : VertexComponents.ofVertex K (⟨0, 1⟩ : RowPair G) =
      VertexComponents.ofVertex K v := by
    obtain ⟨b, g⟩ := v
    fin_cases b
    · exact h0 g
    · change _ = VertexComponents.ofVertex K (⟨1, g⟩ : RowPair G)
      rw [h0 (g * t⁻¹), hadj (g * t⁻¹) j₀, hj₀, mul_one, inv_mul_cancel_right]
  have : Nonempty (RowPair G) := ⟨⟨0, 1⟩⟩
  exact isConnBelow_one_of_connected_graph K fun v w => (hall v).symm.trans (hall w)

/-- The complete pairs among `N + 1` rows. -/
abbrev Pairs (N : ℕ) := Fin ((N + 1) / 2)

/-- Pair factors and, for even `N`, one discrete factor. -/
abbrev Blocks (N : ℕ) := Fin (N / 2 + 1)

variable {N : ℕ} (c : Pairs N → G)

/-- The pair graph, or a discrete complex for a single leftover row. -/
def factor (i : Blocks N) : AbstractSimplicialComplex (RowPair G) :=
  if h : i.val < (N + 1) / 2 then graph a (c ⟨i, h⟩) else ⊥

theorem factor_smul_mem (i : Blocks N) (k : G) {σ : Finset (RowPair G)}
    (hσ : σ ∈ factor a c i) : σ.map ⟨(k • ·), MulAction.injective k⟩ ∈ factor a c i := by
  unfold factor at hσ ⊢
  split_ifs at hσ ⊢
  · exact IsSimplicialAction.smul_mem k hσ
  · obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    exact TauCeti.AbstractSimplicialComplex.mem_bot.mpr ⟨k • v, by simp⟩

/-- The simultaneous restrictions for every pair of rows. -/
def joinCx : AbstractSimplicialComplex (Σ _ : Blocks N, RowPair G) := iJoin (factor a c)

omit [DecidableEq G] in
theorem fiber_map_smul (k : G) (σ : Finset (Σ _ : Blocks N, RowPair G)) (i : Blocks N) :
    fiber (σ.map ⟨(k • ·), MulAction.injective k⟩) i =
      (fiber σ i).map ⟨(k • ·), MulAction.injective k⟩ := by
  ext ⟨b, g⟩
  rw [mem_fiber, ManyTverberg.mem_map_smul_iff, ManyTverberg.mem_map_smul_iff, mem_fiber]
  rfl

instance : (joinCx a c).IsSimplicialAction G where
  smul_mem k σ hσ := by
    obtain ⟨hne, hf⟩ := mem_iJoin_iff.mp hσ
    refine mem_iJoin_iff.mpr ⟨hne.map, fun i => ?_⟩
    rw [fiber_map_smul]
    rcases hf i with h | h
    · left
      rw [h, map_empty]
    · exact Or.inr (factor_smul_mem a c i k h)

theorem isConnBelow_joinCx [Finite G] (ha : Spans a) :
    IsConnBelow N (joinCx a c).Realization := by
  let w : Blocks N → ℕ := fun i => if i.val < (N + 1) / 2 then 1 else 0
  have h := isConnBelow_iJoin (factor a c) w fun i => by
    by_cases hi : i.val < (N + 1) / 2
    · have hf : factor a c i = graph a (c ⟨i, hi⟩) := by rw [factor, dite_eq_left hi]
      rw [hf, show w i = 1 from ite_eq_left hi]
      exact isConnBelow_graph a ha _
    · have hf : factor a c i = ⊥ := by rw [factor, dite_eq_right hi]
      rw [hf, show w i = 0 from ite_eq_right hi, isConnBelow_zero]
      exact ⟨(⊥ : AbstractSimplicialComplex (RowPair G)).vertex ⟨0, 1⟩⟩
  have hw : ∑ i, w i + N / 2 = N := by
    have hcast (i : Fin (N / 2)) : w i.castSucc = 1 := ite_eq_left (by simp; omega)
    rw [Fin.sum_univ_castSucc]
    simp only [hcast, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    simp only [w, Fin.val_last]
    split_ifs <;> omega
  rw [hw] at h
  exact h

/-- Both copies of each label in the discrete factor represent the last row. -/
def row (i : Blocks N) (b : Fin 2) : Fin (N + 1) :=
  ⟨min (2 * i.val + b.val) N, by omega⟩

/-- The offset on each complete pair lies in the specified translate. -/
def Fits (s : Fin (N + 1) → G) : Prop :=
  ∀ m : Pairs N, ∃ j, (s ⟨2 * m.val, by omega⟩)⁻¹ * s ⟨2 * m.val + 1, by omega⟩ = c m * a j

/-- Extend an arbitrary face of the join to a complete assignment of labels. -/
theorem extend_face {σ : Finset (Σ _ : Blocks N, RowPair G)} (hσ : σ ∈ joinCx a c) :
    ∃ s, Fits a c s ∧ ∀ i b g, (⟨i, b, g⟩ : Σ _ : Blocks N, RowPair G) ∈ σ → s (row i b) = g := by
  have hblock (i : Blocks N) : ∃ u : Fin 2 → G,
      (∀ b g, (⟨b, g⟩ : RowPair G) ∈ fiber σ i → u b = g) ∧
      (∀ h : i.val < (N + 1) / 2, ∃ j, (u 0)⁻¹ * u 1 = c ⟨i, h⟩ * a j) ∧
      (¬ i.val < (N + 1) / 2 → u 0 = u 1) := by
    have hf := (mem_iJoin_iff.mp hσ).2 i
    by_cases h : i.val < (N + 1) / 2
    · obtain ⟨g, j, hsub⟩ : ∃ g j, fiber σ i ⊆ edge g (c ⟨i, h⟩ * a j) := by
        rcases hf with he | he
        · exact ⟨1, Classical.choice ‹Nonempty J›, by rw [he]; exact empty_subset _⟩
        · rw [factor, dite_eq_left h] at he
          exact he.2
      refine ⟨fun b => if b = 0 then g else g * (c ⟨i, h⟩ * a j), ?_, fun _ =>
        ⟨j, by simp⟩, fun hn => (hn h).elim⟩
      intro b k hk
      have hm := hsub hk
      simp only [edge, mem_insert, mem_singleton, Sigma.mk.injEq] at hm
      rcases hm with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ <;> simp [eq_of_heq hm]
    · obtain ⟨g, hg⟩ : ∃ g : G, ∀ b k, (⟨b, k⟩ : RowPair G) ∈ fiber σ i → g = k := by
        rcases hf with he | he
        · exact ⟨1, fun b k hk => by rw [he] at hk; simp at hk⟩
        · rw [factor, dite_eq_right h] at he
          obtain ⟨w, hw⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp he
          exact ⟨w.2, fun b k hk => by rw [hw, mem_singleton] at hk; subst hk; rfl⟩
      exact ⟨fun _ => g, hg, fun hn => (h hn).elim, fun _ => rfl⟩
  choose u hu hpair hsingle using hblock
  let s : Fin (N + 1) → G := fun v => u ⟨v.val / 2, by omega⟩ ⟨v.val % 2, by omega⟩
  have hrow (i : Blocks N) (b : Fin 2) : s (row i b) = u i b := by
    have hlt (k : Fin 2) (hk : 2 * i.val + k.val ≤ N) : s (row i k) = u i k := by
      dsimp only [s, row]
      congr 1 <;> apply Fin.ext <;> dsimp <;> omega
    by_cases hh : 2 * i.val + b.val ≤ N
    · exact hlt b hh
    · have hb : b = 1 := by omega
      have he : row i b = row i 0 := Fin.ext (by simp [row]; omega)
      rw [he, hlt 0 (by simp; omega), hb, hsingle i (by omega)]
  refine ⟨s, ?_, fun i b g h => (hrow i b).trans (hu i b g (mem_fiber.mpr h))⟩
  intro m
  let i : Blocks N := ⟨m, by omega⟩
  have h0 : (⟨2 * m.val, by omega⟩ : Fin (N + 1)) = row i 0 := Fin.ext (by simp [i, row]; omega)
  have h1 : (⟨2 * m.val + 1, by omega⟩ : Fin (N + 1)) = row i 1 :=
    Fin.ext (by simp [i, row]; omega)
  rw [h0, h1, hrow, hrow]
  exact hpair i m.isLt

variable {d p q : ℕ}

/-- A labeling is good if all the faces indexed by its labels have a common image point. -/
def IsGood (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (s : Fin (N + 1) → G) : Prop :=
  (⋂ i : G, f '' face (univ.filter fun v => s v = i)).Nonempty

theorem IsGood.mul {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {s : Fin (N + 1) → G}
    (hs : IsGood f s) (k : G) : IsGood f fun v => k * s v := by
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

open PFoldPoints (wt)

/-- For every translate chosen independently in each pair, find a good labeling
satisfying those pair restrictions. -/
theorem exists_good_fits [Fintype G] [Fact p.Prime] (ha : Spans a) (hexp : ∀ g : G, g ^ p = 1)
    (hq : Fintype.card G = q) (hq₂ : 2 ≤ q) (hN : N = (d + 1) * (q - 1))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ s, IsGood f s ∧ Fits a c s := by
  classical
  let _ := (joinCx a c).realizationMulAction G
  have := (joinCx a c).continuousConstSMul_realization G
  let z : (joinCx a c).Realization → G → Fin (N + 1) → ℝ := fun x i v =>
    ∑ m : Blocks N, ∑ b : Fin 2, if row m b = v then x.1 ⟨m, b, i⟩ else 0
  have hz (i : G) : Continuous fun x => z x i := by
    refine continuous_pi fun v => continuous_finsetSum _ fun m _ =>
      continuous_finsetSum _ fun b _ => ?_
    by_cases h : row m b = v
    · simp only [ite_eq_left h]
      exact (continuous_apply _).comp (continuous_realization_coe _)
    · simp only [ite_eq_right h]
      exact continuous_const
  have hnn (x : (joinCx a c).Realization) (i : G) (v : Fin (N + 1)) : 0 ≤ z x i v := by
    refine sum_nonneg fun m _ => sum_nonneg fun b _ => ?_
    split_ifs
    · exact Realization.nonneg _ x _
    · exact le_rfl
  have hsum (x : (joinCx a c).Realization) : ∑ i, wt (z x i) = 1 := by
    have hi (i : G) : wt (z x i) = ∑ m : Blocks N, ∑ b : Fin 2, x.1 ⟨m, b, i⟩ := by
      dsimp only [wt, z]
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_comm]
      simp
    have h := SimplicialJoin.sum_coords _ x
    simp only [Fintype.sum_sigma] at h
    simp only [hi]
    rw [sum_comm, ← h]
    exact sum_congr rfl fun _ _ => sum_comm
  have hsmul (k : G) (x : (joinCx a c).Realization) (i : G) :
      z (k • x) i = z x (k⁻¹ * i) := by
    funext v
    refine sum_congr rfl fun m _ => sum_congr rfl fun b _ => ?_
    split_ifs
    · exact SimplicialJoin.realization_smul_apply _ k x _
    · rfl
  have hc : IsConnBelow ((d + 1) * (q - 1)) (joinCx a c).Realization := by
    rw [← hN]
    exact isConnBelow_joinCx a c ha
  obtain ⟨x, hx⟩ := exists_testCoord_eq hexp hq hq₂ hc z hz hnn hsum hsmul (isCompact_Simplex N)
    (fun x i hi => ⟨fun v => mul_nonneg (inv_nonneg.mpr hi.le) (hnn x i v),
      by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]; exact inv_mul_cancel₀ hi.ne'⟩) hf
  obtain ⟨s, hs, hkey⟩ := extend_face a c ((joinCx a c).support_mem x)
  refine ⟨s, ⟨f ((wt (z x 1))⁻¹ • z x 1), Set.mem_iInter.mpr fun i =>
    ⟨(wt (z x i))⁻¹ • z x i, ⟨⟨fun v => mul_nonneg (inv_nonneg.mpr (hx i).1.le)
      (hnn x i v), by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
        exact inv_mul_cancel₀ (hx i).1.ne'⟩, fun v hv => ?_⟩, (hx i).2⟩⟩, hs⟩
  have hne : z x i v ≠ 0 := by
    intro h0
    exact (mem_supp.mp hv) (by simp [h0])
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra h
  apply hne
  refine sum_eq_zero fun m _ => sum_eq_zero fun b _ => ?_
  split_ifs with he
  · by_contra hne'
    exact h (he ▸ hkey m b i (Finsupp.mem_support_iff.mpr hne'))
  · rfl

end TopComb.HellCounting
