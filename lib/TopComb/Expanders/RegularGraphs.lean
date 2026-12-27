module

public import TopComb.Expanders.SecondEigenvalue
public import TopComb.Expanders.KazhdanPairs

/-!
# Regular expanders

Let `G` be a graph with degrees at most `Δ` and with a lower bound `β` for the Laplace matrix on
the functions with sum zero. Put on each set `{v} × K` a connected bipartite graph of degree
`r - deg v` and join `(u, x)` to `(v, x)` for the edges `uv` of `G`. The result is `r`-regular,
and it has a spectral gap that depends only on `β` and `Δ`. Together with the graphs of bounded
degree on `(ℤ / m)²` this gives `r`-regular graphs with a common gap on `c m²` vertices for all
`m ≥ 1`.

## Main definitions

* `bipartiteCirculant s e`: the bipartite graph on two copies of `ℤ / s`, where `i` is joined to
  `i, i + 1, …, i + e - 1`.
* `fiberGraph G H`: the graph on `V × K` that consists of copies of `G` and of the graphs `H v`
  on the sets `{v} × K`.

## Main results

* `lapGap_fiberGraph`: the gap of `fiberGraph G H` is at least the minimum of the gaps.
* `exists_regular_lapGap`: numbers `r`, `c` and `β > 0` and `r`-regular graphs on `c m²` vertices,
  `m ≥ 1`, with `β ‖x‖² ≤ xᵀ L x` for all `x` with sum zero.
* `exists_regular_lapGap_decade`: such graphs exist with `n` vertices for some `n` between `10^k`
  and `10^(k + 1)`, for all large `k`.
* `exists_isExpanderFamily`: there are families of constant-degree expanders.

## References

* G. A. Margulis, *Explicit constructions of expanders*, Problemy Peredači Informacii 9 (1973).
* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.5.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace TopComb.Expanders

open Laplacian Expansion

/-! ### Bipartite circulant graphs -/

/-- The bipartite graph on two copies of `ℤ / s` in which `i` of the first copy is joined to
`i, i + 1, …, i + e - 1` of the second copy. -/
def bipartiteCirculant (s e : ℕ) : SimpleGraph (Bool × ZMod s) where
  Adj x y := (x.1 = false ∧ y.1 = true ∧ (y.2 - x.2).val < e) ∨
    (x.1 = true ∧ y.1 = false ∧ (x.2 - y.2).val < e)
  symm := ⟨fun _ _ h => h.symm.imp (fun h => ⟨h.2.1, h.1, h.2.2⟩) fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h, h', -⟩ | ⟨h, h', -⟩ <;> rw [h] at h' <;> cases h'⟩

theorem ncard_val_lt {s e : ℕ} [NeZero s] (he : e ≤ s) : {t : ZMod s | t.val < e}.ncard = e := by
  have h1 : {t : ZMod s | t.val < e} =
      (fun n : ℕ => (n : ZMod s)) '' (Finset.range e : Finset ℕ) := by
    ext t
    constructor
    · intro h
      exact ⟨t.val, by simpa using h, ZMod.natCast_zmod_val t⟩
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < e := by simpa using hn
      change (n : ZMod s).val < e
      rwa [ZMod.val_natCast_of_lt (hn'.trans_le he)]
  suffices h3 : Set.InjOn (fun n : ℕ => (n : ZMod s)) (Finset.range e : Finset ℕ) by
    rw [h1, h3.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro a ha b hb hab
  have ha' : a < e := by simpa using ha
  have hb' : b < e := by simpa using hb
  have h2 := congr_arg ZMod.val hab
  simpa only [ZMod.val_natCast_of_lt (ha'.trans_le he),
    ZMod.val_natCast_of_lt (hb'.trans_le he)] using h2

/-- For `e ≤ s` the graph is `e`-regular. -/
theorem ncard_neighborSet_bipartiteCirculant {s e : ℕ} [NeZero s] (he : e ≤ s)
    (x : Bool × ZMod s) : ((bipartiteCirculant s e).neighborSet x).ncard = e := by
  obtain ⟨a, i⟩ := x
  cases a
  · have h1 : (bipartiteCirculant s e).neighborSet (false, i) =
        (fun t => (true, i + t)) '' {t : ZMod s | t.val < e} := by
      ext ⟨b, j⟩
      constructor
      · rintro (⟨-, h, h'⟩ | ⟨h, -⟩)
        · exact ⟨j - i, h', Prod.ext h.symm (by simp)⟩
        · cases h
      · rintro ⟨t, ht, h⟩
        cases h
        exact .inl ⟨rfl, rfl, by simpa using ht⟩
    rw [h1, Set.ncard_image_of_injective _ fun t t' h => by simpa using h, ncard_val_lt he]
  · have h1 : (bipartiteCirculant s e).neighborSet (true, i) =
        (fun t => (false, i - t)) '' {t : ZMod s | t.val < e} := by
      ext ⟨b, j⟩
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h, h'⟩)
        · cases h
        · exact ⟨i - j, h', Prod.ext h.symm (by simp)⟩
      · rintro ⟨t, ht, h⟩
        cases h
        exact .inr ⟨rfl, rfl, by simpa using ht⟩
    rw [h1, Set.ncard_image_of_injective _ fun t t' h => by simpa using h, ncard_val_lt he]

/-- For `e ≥ 2` the graph is connected. -/
theorem connected_bipartiteCirculant {s e : ℕ} [NeZero s] (he : 2 ≤ e) :
    (bipartiteCirculant s e).Connected := by
  have h1 : ∀ i, (bipartiteCirculant s e).Adj (false, i) (true, i) := fun i =>
    .inl ⟨rfl, rfl, by simp; omega⟩
  have h2 : ∀ i, (bipartiteCirculant s e).Adj (false, i) (true, i + 1) := fun i => by
    refine .inl ⟨rfl, rfl, ?_⟩
    change (i + 1 - i).val < e
    rw [add_sub_cancel_left, ← Nat.cast_one, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt he
  have h3 : ∀ n : ℕ, (bipartiteCirculant s e).Reachable (false, 0) (false, (n : ZMod s)) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (ih.trans (h2 _).reachable).trans (h1 _).symm.reachable
  have h4 : ∀ x, (bipartiteCirculant s e).Reachable (false, 0) x := by
    rintro ⟨a, i⟩
    have h5 := h3 i.val
    rw [ZMod.natCast_zmod_val] at h5
    cases a
    · exact h5
    · exact h5.trans (h1 i).reachable
  have : Nonempty (Bool × ZMod s) := ⟨(false, 0)⟩
  exact ⟨fun x y => (h4 x).symm.trans (h4 y)⟩

/-! ### Graphs over a graph -/

variable {V K : Type*}

/-- The graph on `V × K` that consists of a copy of `G` on every set `V × {x}` and of the graph
`H v` on every set `{v} × K`. -/
def fiberGraph (G : SimpleGraph V) (H : V → SimpleGraph K) : SimpleGraph (V × K) where
  Adj p q := (G.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ (H p.1).Adj p.2 q.2)
  symm := ⟨fun p q h => by
    rcases h with h | h
    · exact .inl ⟨h.1.symm, h.2.symm⟩
    · exact .inr ⟨h.1.symm, h.1 ▸ h.2.symm⟩⟩
  loopless := ⟨fun p h => by
    rcases h with h | h
    · exact G.irrefl h.1
    · exact (H p.1).irrefl h.2⟩

theorem ncard_neighborSet_fiberGraph [Finite V] [Finite K] (G : SimpleGraph V)
    (H : V → SimpleGraph K) (p : V × K) : ((fiberGraph G H).neighborSet p).ncard =
      (G.neighborSet p.1).ncard + ((H p.1).neighborSet p.2).ncard := by
  obtain ⟨u, x⟩ := p
  have h1 : (fiberGraph G H).neighborSet (u, x) =
      (fun v => (v, x)) '' G.neighborSet u ∪ (fun y => (u, y)) '' (H u).neighborSet x := by
    ext ⟨v, y⟩
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact .inl ⟨v, h, Prod.ext rfl h'⟩
      · exact .inr ⟨y, h', Prod.ext h rfl⟩
    · rintro (⟨w, h, h'⟩ | ⟨w, h, h'⟩)
      · cases h'
        exact .inl ⟨h, rfl⟩
      · cases h'
        exact .inr ⟨rfl, h⟩
  rw [h1, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ fun v v' h => (Prod.ext_iff.1 h).1,
    Set.ncard_image_of_injective _ fun v v' h => (Prod.ext_iff.1 h).2]
  rw [Set.disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ ⟨y, hy, h⟩
  have h2 : u = v := (Prod.ext_iff.1 h).1
  exact G.irrefl (h2 ▸ hv : G.Adj u u)

variable [Fintype V] [Fintype K]

/-- The energy of a function on `V × K` is the sum of the energies on the copies of `G` and on the
graphs `H v`. -/
theorem energy_fiberGraph (G : SimpleGraph V) (H : V → SimpleGraph K) (f : V × K → ℝ) :
    Spectral.energy (fiberGraph G H) f = ∑ x, Spectral.energy G (fun v => f (v, x)) +
      ∑ v, Spectral.energy (H v) fun x => f (v, x) := by
  classical
  have h1 : ∀ u x v y, (if (fiberGraph G H).Adj (u, x) (v, y) then
      (f (u, x) - f (v, y)) ^ 2 else 0) =
      (if x = y then if G.Adj u v then (f (u, x) - f (v, y)) ^ 2 else 0 else 0) +
      if u = v then if (H u).Adj x y then (f (u, x) - f (v, y)) ^ 2 else 0 else 0 := by
    intro u x v y
    have h2 : (fiberGraph G H).Adj (u, x) (v, y) ↔
      (G.Adj u v ∧ x = y) ∨ (u = v ∧ (H u).Adj x y) := Iff.rfl
    simp only [h2]
    by_cases huv : u = v
    · subst huv
      by_cases h : (H u).Adj x y <;> simp [h]
    · by_cases h : G.Adj u v <;> by_cases hxy : x = y <;> simp [h, huv, hxy]
  simp only [Spectral.energy, Fintype.sum_prod_type]
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
  congr 1
  trans ∑ u, ∑ x, ∑ v, ∑ y, ((if x = y then if G.Adj u v then (f (u, x) - f (v, y)) ^ 2 else 0
      else 0) + if u = v then if (H u).Adj x y then (f (u, x) - f (v, y)) ^ 2 else 0 else 0)
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← h1]
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The gap of a graph over a graph**: a common lower bound `β` for the Laplace matrices of `G`
and of all `H v` on the functions with sum zero is a lower bound for the whole graph. -/
theorem lapGap_fiberGraph [Nonempty K] {G : SimpleGraph V} {H : V → SimpleGraph K} {β : ℝ}
    (hG : LapGap G β) (hH : ∀ v, LapGap (H v) β) : LapGap (fiberGraph G H) β := by
  classical
  intro f hf
  rw [energy_fiberGraph]
  rw [Fintype.sum_prod_type] at hf ⊢
  set k : ℝ := (Fintype.card K : ℝ) with hk
  have hk0 : 0 < k := Nat.cast_pos.2 Fintype.card_pos
  -- the means over the sets `{v} × K`
  set g : V → ℝ := fun v => (∑ x, f (v, x)) / k with hg
  have hgk : ∀ v, ∑ x, f (v, x) = k * g v := fun v => by
    rw [hg]
    field_simp
  have h1 : ∀ v, β * ∑ x, (f (v, x) - g v) ^ 2 ≤ Spectral.energy (H v) fun x => f (v, x) :=
    fun v => by
      have h2 := hH v (fun x => f (v, x) - g v) (by
        rw [Finset.sum_sub_distrib, hgk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          sub_self])
      simpa only [Spectral.energy, sub_sub_sub_cancel_right] using h2
  have h2 : ∀ v, ∑ x, f (v, x) ^ 2 = ∑ x, (f (v, x) - g v) ^ 2 + k * g v ^ 2 := fun v => by
    have h3 : ∀ x, (f (v, x) - g v) ^ 2 = f (v, x) ^ 2 - 2 * g v * f (v, x) + g v ^ 2 :=
      fun x => by ring
    simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hgk,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hk]
    ring
  -- the energy of the means
  have h3 : k * Spectral.energy G g ≤ ∑ x, Spectral.energy G fun v => f (v, x) := by
    simp only [Spectral.energy]
    rw [← Finset.sum_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    calc k * ∑ u, ∑ v, (if G.Adj u v then (g u - g v) ^ 2 else 0)
        = ∑ u, ∑ v, k * (if G.Adj u v then (g u - g v) ^ 2 else 0) := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ u, ∑ v, ∑ x, (if G.Adj u v then (f (u, x) - f (v, x)) ^ 2 else 0) := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          split_ifs
          · have h4 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x => f (u, x) - f (v, x))
            rw [Finset.sum_sub_distrib, hgk, hgk, Finset.card_univ, ← hk, ← mul_sub, mul_pow, sq k,
              mul_assoc] at h4
            exact le_of_mul_le_mul_left h4 hk0
          · simp
      _ = ∑ x, ∑ u, ∑ v, (if G.Adj u v then (f (u, x) - f (v, x)) ^ 2 else 0) := by
          rw [Finset.sum_comm (s := (univ : Finset K))]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  have h4 : β * ∑ v, g v ^ 2 ≤ Spectral.energy G g := hG g (by
    rw [hg]
    simp only
    rw [← Finset.sum_div, hf, zero_div])
  calc β * ∑ v, ∑ x, f (v, x) ^ 2
      = k * (β * ∑ v, g v ^ 2) + ∑ v, β * ∑ x, (f (v, x) - g v) ^ 2 := by
        simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    _ ≤ k * Spectral.energy G g + ∑ v, Spectral.energy (H v) fun x => f (v, x) :=
        add_le_add (mul_le_mul_of_nonneg_left h4 hk0.le) (Finset.sum_le_sum fun v _ => h1 v)
    _ ≤ _ := by gcongr

omit [Fintype K] in
theorem lapGap_comap {W : Type*} [Fintype W] {G : SimpleGraph V} {β : ℝ} (h : LapGap G β)
    (e : W ≃ V) : LapGap (G.comap e) β := by
  classical
  intro f hf
  have h1 := h (fun v => f (e.symm v)) (by rwa [Equiv.sum_comp e.symm])
  rw [Equiv.sum_comp e.symm fun w => f w ^ 2] at h1
  refine h1.trans_eq ?_
  simp only [Spectral.energy]
  rw [← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp e]
  simp

/-! ### Regular graphs with a common gap -/

/-- **Regular graphs with a common spectral gap.** There are numbers `r ≥ 3`, `c ≥ 1` and `β > 0`
such that for every `m ≥ 1` there is an `r`-regular graph on `c m²` vertices with
`β ‖x‖² ≤ xᵀ L x` for all `x` with sum zero
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem exists_regular_lapGap : ∃ (r c : ℕ) (β : ℝ), 3 ≤ r ∧ 1 ≤ c ∧ 0 < β ∧ ∀ m : ℕ, 1 ≤ m →
    ∃ G : SimpleGraph (Fin (c * m ^ 2)), (∀ v, (G.neighborSet v).ncard = r) ∧ LapGap G β := by
  obtain ⟨Δ, β, hβ, h⟩ := exists_lapGap_of_affineAction
  set s := Δ + 3 with hs
  have : NeZero s := ⟨by omega⟩
  set γ : ℝ := 2 / (Fintype.card (Bool × ZMod s) : ℝ) ^ 3 with hγ
  have hγ0 : 0 < γ := by
    have : (0 : ℝ) < Fintype.card (Bool × ZMod s) := Nat.cast_pos.2 Fintype.card_pos
    positivity
  refine ⟨s, 2 * s, min β γ, by omega, by omega, lt_min hβ hγ0, fun m hm => ?_⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨G, hdeg, hgap⟩ := h m
  set H : (Fin 2 → ZMod m) → SimpleGraph (Bool × ZMod s) :=
    fun v => bipartiteCirculant s (s - (G.neighborSet v).ncard) with hH
  have hcard : Fintype.card ((Fin 2 → ZMod m) × (Bool × ZMod s)) = 2 * s * m ^ 2 := by
    simp [ZMod.card]
    ring
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨(fiberGraph G H).comap e, fun v => ?_, lapGap_comap ?_ e⟩
  · have h1 : ((fiberGraph G H).comap e).neighborSet v = e ⁻¹' (fiberGraph G H).neighborSet (e v) :=
      rfl
    rw [h1, Set.ncard_preimage_of_injective_subset_range e.injective
      (by rw [e.surjective.range_eq]; exact Set.subset_univ _), ncard_neighborSet_fiberGraph,
      ncard_neighborSet_bipartiteCirculant (Nat.sub_le _ _)]
    have := hdeg (e v).1
    omega
  · refine lapGap_fiberGraph (hgap.mono (min_le_left _ _)) fun v => ?_
    refine (lapGap_of_connected (connected_bipartiteCirculant ?_)).mono (min_le_right _ _)
    have := hdeg v
    omega

/-- **Regular expanders in every decade.** There are numbers `r ≥ 3` and `β > 0` such that for all
large `k` there is an `r`-regular graph `G` with `10^k ≤ n < 10^(k+1)` vertices and `μ₂(G) ≥ β`
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem exists_regular_lapGap_decade : ∃ (r : ℕ) (β : ℝ) (k₀ : ℕ), 3 ≤ r ∧ 0 < β ∧ ∀ k, k₀ ≤ k →
    ∃ n : ℕ, 10 ^ k ≤ n ∧ n < 10 ^ (k + 1) ∧ ∃ G : SimpleGraph (Fin n),
      (∀ v, (G.neighborSet v).ncard = r) ∧ β ≤ secondEigenvalue G := by
  obtain ⟨r, c, β, hr, hc, hβ, h⟩ := exists_regular_lapGap
  refine ⟨r, β, c, hr, hβ, fun k hk => ?_⟩
  have hck : c < 10 ^ k := hk.trans_lt (Nat.lt_pow_self (by norm_num))
  -- the smallest `m` with `c m² ≥ 10^k`
  have hex : ∃ m, 10 ^ k ≤ c * m ^ 2 := ⟨10 ^ k, by
    calc 10 ^ k = 1 * (10 ^ k * 1) := by ring
      _ ≤ c * (10 ^ k * 10 ^ k) := by gcongr; exact Nat.one_le_pow _ _ (by norm_num)
      _ = _ := by ring⟩
  set m := Nat.find hex with hm
  have hm1 : 10 ^ k ≤ c * m ^ 2 := Nat.find_spec hex
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have h3 : m ^ 2 ≤ 1 := by
      have : m ≤ 1 := by omega
      calc m ^ 2 ≤ 1 ^ 2 := by gcongr
        _ = 1 := by norm_num
    have := (hm1.trans (Nat.mul_le_mul_left c h3))
    omega
  have hm3 : c * (m - 1) ^ 2 < 10 ^ k := not_le.1 (Nat.find_min hex (by omega))
  have hm4 : m ^ 2 ≤ 4 * (m - 1) ^ 2 := by
    calc m ^ 2 ≤ (2 * (m - 1)) ^ 2 := by gcongr; omega
      _ = _ := by ring
  obtain ⟨G, hG, hgap⟩ := h m (by omega)
  refine ⟨c * m ^ 2, hm1, ?_, G, hG, ?_⟩
  · calc c * m ^ 2 ≤ c * (4 * (m - 1) ^ 2) := Nat.mul_le_mul_left c hm4
      _ = 4 * (c * (m - 1) ^ 2) := by ring
      _ < 10 * 10 ^ k := by omega
      _ = 10 ^ (k + 1) := by ring
  · refine (lapGap_iff_le_secondEigenvalue ?_).1 hgap
    rw [Fintype.card_fin]
    nlinarith

/-- **Families of constant-degree expanders exist**: for some `r ≥ 3` there are `r`-regular graphs
with numbers of vertices tending to infinity and with a common positive lower bound for the edge
expansion (J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem exists_isExpanderFamily : ∃ (r : ℕ) (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))),
    3 ≤ r ∧ IsExpanderFamily G r := by
  obtain ⟨r, c, β, hr, hc, hβ, h⟩ := exists_regular_lapGap
  choose G hG hgap using fun m : ℕ => h (m + 2) (by omega)
  have hn : ∀ i : ℕ, i + 2 ≤ c * (i + 2) ^ 2 := fun i => by
    calc i + 2 = 1 * ((i + 2) * 1) := by ring
      _ ≤ c * ((i + 2) * (i + 2)) := by gcongr; omega
      _ = _ := by ring
  refine ⟨r, _, G, hr, hG, ?_, β / 2, by positivity, fun i => ?_⟩
  · refine tendsto_atTop_mono (fun i => ?_) tendsto_id
    rw [Fintype.card_fin, id]
    exact (Nat.le_add_right i 2).trans (hn i)
  · have h1 := (hgap i).le_two_mul_edgeExpansion (by
      rw [Fintype.card_fin]
      exact (Nat.le_add_left 2 i).trans (hn i))
    linarith

end TopComb.Expanders
