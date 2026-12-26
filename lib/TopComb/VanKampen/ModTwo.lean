module

public import TopComb.VanKampen.Embedding
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# The van Kampen obstruction mod 2 and the parity of the number of intersections

The reduction mod 2 of the van Kampen obstruction, `vanKampenClassModTwo K n`, is a class in
`H^{2n}_{𝔖₂}(Π_2^{(n,n)}(K); ℤ/2)`. For a map `f : |K| → ℝ^{2n}` in general position it is the
class of the cochain `σ × τ ↦ #(f(σ) ∩ f(τ)) mod 2` (`parityCocycle`), where the pairs `(x, y)` with
`x ∈ σ`, `y ∈ τ`, `f(x) = f(y)` are counted.

* `vanKampenClassModTwo_eq_mk`: every map in general position represents the class by its parities;
* `exists_parity_eq_of_injective`: **parity criterion.** If `|K|` embeds in `ℝ^{2n}`, then for every
  map `f` in general position there is a function `b` on the ordered pairs of disjoint faces of
  dimensions adding up to `2n - 1`, symmetric in the two faces, such that
  `#(f(σ) ∩ f(τ)) ≡ ∑_{v ∈ σ} b(σ - v, τ) + ∑_{w ∈ τ} b(σ, τ - w) mod 2` for all pairs of disjoint
  `n`-faces;
* `IsPairCycle K n Z`: a finite set `Z` of ordered pairs of disjoint `n`-faces, closed under the
  exchange of the faces, such that for every `n`-face `σ` and every `(n-1)`-face `ρ` the number of
  `(σ, τ) ∈ Z` with `ρ ⊆ τ` is even: a mod 2 cycle of the quotient of the deleted product;
* `intersectionNumber Z f`: the number of intersections `f(x) = f(y)` for the unordered pairs of
  `Z`;
* `intersectionNumber_mod_two_eq`: its parity does not depend on the map `f` in general position;
* `even_intersectionNumber`: it is even if the mod 2 class vanishes, in particular if `|K|` embeds
  in `ℝ^{2n}`; so one map in general position with an odd number of intersections shows that `K`
  does not embed in `ℝ^{2n}` (`not_injective_of_odd_intersectionNumber`).

This is the argument of E. R. van Kampen, *Komplexe in euklidischen Räumen* (1932), for the
nonembeddability of the `n`-skeleton of the `(2n+2)`-simplex and of the join of `n + 1` copies of
three points; see `VanKampen/Examples.lean` for these two complexes.
-/

noncomputable section

open Finset

namespace TopComb.VanKampen

variable {N n : ℕ} {K K' : Cx N}

/-! ### The class mod 2 -/

/-- The reduction mod 2 of the van Kampen obstruction. -/
def vanKampenClassModTwo (K : Cx N) (n : ℕ) :
    EquivariantCohomology K ![n, n] (2 * n) (2 * n) (ZMod 2) :=
  EquivariantCohomology.map (Int.castAddHom (ZMod 2)) (vanKampenClass K n)

/-- The parity cocycle of a map `f`: the reduction mod 2 of the cocycle of intersection numbers. Its
value on a pair of disjoint `n`-faces is the parity of the number of their intersections, if `f` is
in general position (`parityCocycle_apply`). -/
def parityCocycle (K : Cx N) (n : ℕ) (f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ) :
    cocycles K ![n, n] (2 * n) (2 * n) (ZMod 2) :=
  EquivariantCohomology.mapCocycles (Int.castAddHom (ZMod 2)) (intersectionCocycle K n f)

/-- The intersection number has the parity of the number of coincidences. -/
theorem intCast_interNum {r d : ℕ} {dd : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) {σ : Fin r → Finset (Fin (N + 1))} (hσ : IsCell K dd ((r - 1) * d) σ) :
    ((interNum f σ : ℤ) : ZMod 2) = ((interPts f σ).ncard : ZMod 2) := by
  rw [hf.interNum_eq hσ, hf.ncard_interPts hσ]
  push_cast
  rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

theorem parityCocycle_apply {f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ} (hf : IsGP K ![n, n] f)
    {σ : Fin 2 → Finset (Fin (N + 1))} (hσ : ∀ i, σ i ∈ K.faces) (hd : Disjoint (σ 0) (σ 1))
    (hn : ∀ i, #(σ i) = n + 1) :
    (parityCocycle K n f).1 σ = ((interPts f σ).ncard : ZMod 2) := by
  have h : IsCell K ![n, n] ((2 - 1) * (2 * n)) σ := by
    rw [← two_mul_eq]
    exact isCell_pair_iff.2 ⟨hσ, hd, hn⟩
  rw [← intCast_interNum hf h, ← intersectionCocycle_apply f hσ hd hn]
  rfl

/-- **Every map in general position represents the mod 2 van Kampen obstruction** by the parities of
the numbers of intersections of the images of disjoint `n`-faces. -/
theorem vanKampenClassModTwo_eq_mk (hn : 1 ≤ n) {f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ}
    (hf : IsGP K ![n, n] f) : vanKampenClassModTwo K n = .mk (parityCocycle K n f) := by
  rw [vanKampenClassModTwo, vanKampenClass_eq_mk hn hf, EquivariantCohomology.map_mk]
  rfl

/-- Naturality of the mod 2 class for subcomplexes. -/
theorem restrict_vanKampenClassModTwo (hn : 1 ≤ n) (h : K'.faces ⊆ K.faces) :
    EquivariantCohomology.restrict (isPiCell_of_faces_subset h) (vanKampenClassModTwo K n) =
      vanKampenClassModTwo K' n := by
  rw [vanKampenClassModTwo, ← EquivariantCohomology.map_restrict, restrict_vanKampenClass hn h]
  rfl

theorem vanKampenClassModTwo_eq_zero (h : vanKampenClass K n = 0) :
    vanKampenClassModTwo K n = 0 := by
  rw [vanKampenClassModTwo, h, map_zero]

/-- If the mod 2 class does not vanish, the integral van Kampen obstruction does not vanish. -/
theorem vanKampenClass_ne_zero_of_modTwo (h : vanKampenClassModTwo K n ≠ 0) :
    vanKampenClass K n ≠ 0 :=
  fun h0 => h (vanKampenClassModTwo_eq_zero h0)

/-! ### Mod 2 coboundaries on pairs of faces -/

theorem units_smul_zmod_two {u : ℤ} (hu : u = 1 ∨ u = -1) (a : ZMod 2) : u • a = a := by
  rcases hu with rfl | rfl
  · exact one_smul _ _
  · rw [neg_smul, one_smul, ZMod.neg_eq_self_mod_two]

theorem equivariant_modTwo_swap {d m : ℕ} {dd : Fin 2 → ℕ}
    {b : (Fin 2 → Finset (Fin (N + 1))) → ZMod 2}
    (hb : b ∈ equivariantCochains K dd d m (ZMod 2)) (σ τ : Finset (Fin (N + 1))) :
    b ![τ, σ] = b ![σ, τ] := by
  have h := (mem_equivariantCochains_iff.1 hb).2 (Equiv.swap 0 1) ![σ, τ]
  rw [units_smul_zmod_two (twist_eq_one_or _ _ _)] at h
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> simp [tupAct]

theorem isCell_pair_iff' {σ τ : Finset (Fin (N + 1))} :
    IsCell K ![n, n] (2 * n) ![σ, τ] ↔
      σ ∈ K.faces ∧ τ ∈ K.faces ∧ Disjoint σ τ ∧ #σ = n + 1 ∧ #τ = n + 1 := by
  rw [isCell_pair_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  exact and_assoc

/-- The mod 2 coboundary on a pair of disjoint `n`-faces, `n ≥ 1`. -/
theorem coboundaryMap_modTwo_apply (hn : 1 ≤ n) (b : (Fin 2 → Finset (Fin (N + 1))) → ZMod 2)
    {σ τ : Finset (Fin (N + 1))} (h : IsCell K ![n, n] (2 * n) ![σ, τ]) :
    coboundaryMap K ![n, n] (ZMod 2) b ![σ, τ] =
      ∑ v ∈ σ, b ![σ.erase v, τ] + ∑ w ∈ τ, b ![σ, τ.erase w] := by
  classical
  obtain ⟨-, -, -, h1, h2⟩ := isCell_pair_iff'.1 h
  have hu : ∀ i v, incid ![σ, τ] i v = 1 ∨ incid ![σ, τ] i v = -1 := fun i v =>
    neg_one_pow_eq_or ℤ _
  rw [coboundaryMap_apply, ite_eq_left h.1, Fin.sum_univ_two]
  congr 1
  · refine sum_congr rfl fun v _ => ?_
    rw [ite_eq_left (by change 2 ≤ #σ; omega), units_smul_zmod_two (hu _ _)]
    congr 1
    funext i
    fin_cases i <;> simp [delFacet]
  · refine sum_congr rfl fun v _ => ?_
    rw [ite_eq_left (by change 2 ≤ #τ; omega), units_smul_zmod_two (hu _ _)]
    congr 1
    funext i
    fin_cases i <;> simp [delFacet]

/-- **The parity criterion.** If the mod 2 van Kampen obstruction of `K` vanishes, then for every
map `f : |K| → ℝ^{2n}` in general position there is a symmetric function `b` on ordered pairs of
faces such that for all disjoint `n`-faces `σ`, `τ` of `K` the number of intersections of `f(σ)` and
`f(τ)` is congruent to `∑_{v ∈ σ} b(σ - v, τ) + ∑_{w ∈ τ} b(σ, τ - w)` mod 2. -/
theorem exists_parity_eq (hn : 1 ≤ n) (h : vanKampenClassModTwo K n = 0)
    {f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ} (hf : IsGP K ![n, n] f) :
    ∃ b : Finset (Fin (N + 1)) → Finset (Fin (N + 1)) → ZMod 2, (∀ σ τ, b σ τ = b τ σ) ∧
      ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint σ τ → #σ = n + 1 → #τ = n + 1 →
        ((interPts f ![σ, τ]).ncard : ZMod 2) =
          ∑ v ∈ σ, b (σ.erase v) τ + ∑ w ∈ τ, b σ (τ.erase w) := by
  rw [vanKampenClassModTwo_eq_mk hn hf, EquivariantCohomology.mk_eq_zero_iff,
    mem_coboundaries_iff (by omega)] at h
  obtain ⟨b, hb, hbf⟩ := h
  refine ⟨fun σ τ => b ![σ, τ], fun σ τ => (equivariant_modTwo_swap hb σ τ).symm,
    fun σ hσ τ hτ hd h1 h2 => ?_⟩
  have hc : IsCell K ![n, n] (2 * n) ![σ, τ] := isCell_pair_iff'.2 ⟨hσ, hτ, hd, h1, h2⟩
  have hc' := isCell_pair_iff.1 hc
  rw [← parityCocycle_apply hf hc'.1 hc'.2.1 hc'.2.2, ← hbf, coboundaryMap_modTwo_apply hn b hc]

/-- **The parity criterion for embeddings**: if `|K|` has an injective continuous map to `ℝ^{2n}`,
the parities of the numbers of intersections of every map in general position are the coboundary of
a symmetric mod 2 function on pairs of faces. -/
theorem exists_parity_eq_of_injective (hn : 1 ≤ n)
    (e : C(K.space, EuclideanSpace ℝ (Fin (2 * n)))) (he : Function.Injective e)
    {f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ} (hf : IsGP K ![n, n] f) :
    ∃ b : Finset (Fin (N + 1)) → Finset (Fin (N + 1)) → ZMod 2, (∀ σ τ, b σ τ = b τ σ) ∧
      ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint σ τ → #σ = n + 1 → #τ = n + 1 →
        ((interPts f ![σ, τ]).ncard : ZMod 2) =
          ∑ v ∈ σ, b (σ.erase v) τ + ∑ w ∈ τ, b σ (τ.erase w) :=
  exists_parity_eq hn
    (vanKampenClassModTwo_eq_zero (vanKampenClass_eq_zero_of_injective hn e he)) hf

/-! ### Mod 2 cycles of pairs of faces -/

/-- A mod 2 cycle of dimension `2n` in the quotient of the deleted product of `K` by the exchange of
the factors: a set of ordered pairs of disjoint `n`-faces, closed under the exchange, such that for
all `σ`, `ρ` with `#ρ = n` the number of pairs `(σ, τ)` in it with `ρ ⊆ τ` is even. -/
structure IsPairCycle (K : Cx N) (n : ℕ)
    (Z : Finset (Finset (Fin (N + 1)) × Finset (Fin (N + 1)))) : Prop where
  /-- The members are pairs of disjoint `n`-faces of `K`. -/
  isCell : ∀ p ∈ Z, p.1 ∈ K.faces ∧ p.2 ∈ K.faces ∧ Disjoint p.1 p.2 ∧ #p.1 = n + 1 ∧ #p.2 = n + 1
  /-- The set is closed under the exchange of the two faces. -/
  swap_mem : ∀ p ∈ Z, p.swap ∈ Z
  /-- Every `(n, n-1)`-cell is contained in an even number of members. -/
  even_card : ∀ σ ρ : Finset (Fin (N + 1)), #ρ = n → Even #{p ∈ Z | p.1 = σ ∧ ρ ⊆ p.2}

/-- One representative of each unordered pair in `Z`: the pairs `(σ, τ)` with `min σ < min τ`. -/
def pairReps (Z : Finset (Finset (Fin (N + 1)) × Finset (Fin (N + 1)))) :
    Finset (Finset (Fin (N + 1)) × Finset (Fin (N + 1))) :=
  {p ∈ Z | minV p.1 < minV p.2}

/-- The number of intersections `f(x) = f(y)`, `x ∈ σ`, `y ∈ τ`, for the unordered pairs `{σ, τ}`
of `Z`. -/
def intersectionNumber {d : ℕ} (Z : Finset (Finset (Fin (N + 1)) × Finset (Fin (N + 1))))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : ℕ :=
  ∑ p ∈ pairReps Z, (interPts f ![p.1, p.2]).ncard

theorem minV_mem {s : Finset (Fin (N + 1))} (hs : s.Nonempty) : minV s ∈ s := by
  rw [minV, dite_eq_left hs]
  exact min'_mem s hs

theorem minV_le {s : Finset (Fin (N + 1))} {v : Fin (N + 1)} (hv : v ∈ s) : minV s ≤ v := by
  rw [minV, dite_eq_left ⟨v, hv⟩]
  exact min'_le s v hv

theorem sum_erase_eq_sum_powersetCard {τ : Finset (Fin (N + 1))} (hτ : #τ = n + 1)
    (F : Finset (Fin (N + 1)) → ZMod 2) :
    ∑ w ∈ τ, F (τ.erase w) = ∑ ρ ∈ τ.powersetCard n, F ρ := by
  refine sum_bij (fun w _ => τ.erase w) (fun w hw => ?_) (fun a ha b _ h => ?_) (fun ρ hρ => ?_)
    fun _ _ => rfl
  · rw [mem_powersetCard, card_erase_of_mem hw]
    exact ⟨erase_subset _ _, by omega⟩
  · by_contra hab
    exact notMem_erase a τ (h ▸ mem_erase.2 ⟨hab, ha⟩)
  · obtain ⟨hρτ, hc⟩ := mem_powersetCard.1 hρ
    have h1 : #(τ \ ρ) = 1 := by
      rw [card_sdiff_of_subset hρτ]
      omega
    obtain ⟨w, hw⟩ := card_eq_one.1 h1
    refine ⟨w, (mem_sdiff.1 (hw ▸ mem_singleton_self w)).1, ?_⟩
    rw [erase_eq, ← hw, Finset.sdiff_sdiff_eq_self hρτ]

/-- **A mod 2 cycle annihilates coboundaries.** -/
theorem sum_coboundaryMap_pairReps (hn : 1 ≤ n) {d m : ℕ}
    {Z : Finset (Finset (Fin (N + 1)) × Finset (Fin (N + 1)))} (hZ : IsPairCycle K n Z)
    {b : (Fin 2 → Finset (Fin (N + 1))) → ZMod 2}
    (hb : b ∈ equivariantCochains K ![n, n] d m (ZMod 2)) :
    ∑ p ∈ pairReps Z, coboundaryMap K ![n, n] (ZMod 2) b ![p.1, p.2] = 0 := by
  classical
  let g : Finset (Fin (N + 1)) × Finset (Fin (N + 1)) → ZMod 2 :=
    fun p => ∑ w ∈ p.2, b ![p.1, p.2.erase w]
  have hrep : ∀ p ∈ Z, coboundaryMap K ![n, n] (ZMod 2) b ![p.1, p.2] = g p + g p.swap := by
    intro p hp
    rw [coboundaryMap_modTwo_apply hn b (isCell_pair_iff'.2 (hZ.isCell p hp)), add_comm]
    exact congrArg (g p + ·) (sum_congr rfl fun v _ => equivariant_modTwo_swap hb _ _)
  -- the sum over the unordered pairs is a sum over the ordered pairs
  have hsplit : ∑ p ∈ pairReps Z, (g p + g p.swap) = ∑ p ∈ Z, g p := by
    rw [sum_add_distrib, ← sum_filter_add_sum_filter_not Z (fun p => minV p.1 < minV p.2) g]
    refine congrArg _ (sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
      fun _ _ => rfl)
    · intro p hp
      obtain ⟨hpZ, hlt⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨hZ.swap_mem p hpZ, hlt.not_gt⟩
    · intro p hp
      obtain ⟨hpZ, hle⟩ := mem_filter.1 hp
      obtain ⟨h1, h2, hd, -⟩ := hZ.isCell p hpZ
      refine mem_filter.2 ⟨hZ.swap_mem p hpZ, lt_of_le_of_ne (not_lt.1 hle) fun h => ?_⟩
      exact disjoint_left.1 hd (minV_mem (K.nonempty_of_mem _ h1))
        (h ▸ minV_mem (K.nonempty_of_mem _ h2))
  refine (sum_congr rfl fun p hp => hrep p (mem_filter.1 hp).1).trans (hsplit.trans ?_)
  -- each `(n, n-1)`-cell occurs an even number of times
  calc ∑ p ∈ Z, g p
      = ∑ p ∈ Z, ∑ q ∈ univ ×ˢ univ.powersetCard n,
          if p.1 = q.1 ∧ q.2 ⊆ p.2 then b ![q.1, q.2] else 0 := by
        refine sum_congr rfl fun p hp => ?_
        change ∑ w ∈ p.2, b ![p.1, p.2.erase w] = _
        rw [sum_erase_eq_sum_powersetCard (hZ.isCell p hp).2.2.2.2 fun ρ => b ![p.1, ρ],
          sum_product, eq_comm, sum_eq_single p.1]
        · simp only [true_and]
          rw [← sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext ρ
          simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
          exact and_comm
        · intro q _ hq
          exact sum_eq_zero fun ρ _ => ite_eq_right fun h => hq h.1.symm
        · exact fun h => absurd (mem_univ _) h
    _ = ∑ q ∈ univ ×ˢ univ.powersetCard n, #{p ∈ Z | p.1 = q.1 ∧ q.2 ⊆ p.2} • b ![q.1, q.2] := by
        rw [sum_comm]
        exact sum_congr rfl fun q _ => by rw [← sum_filter, sum_const]
    _ = 0 := by
        refine sum_eq_zero fun q hq => ?_
        have h := hZ.even_card q.1 q.2 (mem_powersetCard.1 (mem_product.1 hq).2).2
        rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff_even).2 h, zero_mul]

theorem natCast_intersectionNumber {Z : Finset (Finset (Fin (N + 1)) × Finset (Fin (N + 1)))}
    (hZ : IsPairCycle K n Z) {f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ} (hf : IsGP K ![n, n] f) :
    (intersectionNumber Z f : ZMod 2) =
      ∑ p ∈ pairReps Z, (parityCocycle K n f).1 ![p.1, p.2] := by
  rw [intersectionNumber, Nat.cast_sum]
  refine sum_congr rfl fun p hp => ?_
  have hc := isCell_pair_iff.1 (isCell_pair_iff'.2 (hZ.isCell p (mem_filter.1 hp).1))
  exact (parityCocycle_apply hf hc.1 hc.2.1 hc.2.2).symm

/-- **The parity of the number of intersections is an invariant.** For a mod 2 cycle `Z` of pairs of
disjoint `n`-faces the parity of the number of intersections of the images of the pairs of `Z` is
the same for all maps `|K| → ℝ^{2n}` in general position. -/
theorem intersectionNumber_mod_two_eq (hn : 1 ≤ n)
    {Z : Finset (Finset (Fin (N + 1)) × Finset (Fin (N + 1)))} (hZ : IsPairCycle K n Z)
    {f g : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ} (hf : IsGP K ![n, n] f) (hg : IsGP K ![n, n] g) :
    intersectionNumber Z f % 2 = intersectionNumber Z g % 2 := by
  refine (ZMod.natCast_eq_natCast_iff' _ _ 2).1 ?_
  rw [natCast_intersectionNumber hZ hf, natCast_intersectionNumber hZ hg, ← sub_eq_zero,
    ← sum_sub_distrib]
  have h : EquivariantCohomology.mk (parityCocycle K n f) = .mk (parityCocycle K n g) :=
    (vanKampenClassModTwo_eq_mk hn hf).symm.trans (vanKampenClassModTwo_eq_mk hn hg)
  rw [EquivariantCohomology.mk_eq_mk_iff, mem_coboundaries_iff (by omega)] at h
  obtain ⟨b, hb, hbf⟩ := h
  rw [← sum_coboundaryMap_pairReps hn hZ hb, hbf]
  rfl

/-- If the mod 2 van Kampen obstruction of `K` vanishes, the number of intersections over every mod
2 cycle is even, for every map in general position. -/
theorem even_intersectionNumber (hn : 1 ≤ n) (h : vanKampenClassModTwo K n = 0)
    {Z : Finset (Finset (Fin (N + 1)) × Finset (Fin (N + 1)))} (hZ : IsPairCycle K n Z)
    {f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ} (hf : IsGP K ![n, n] f) :
    Even (intersectionNumber Z f) := by
  rw [vanKampenClassModTwo_eq_mk hn hf, EquivariantCohomology.mk_eq_zero_iff,
    mem_coboundaries_iff (by omega)] at h
  obtain ⟨b, hb, hbf⟩ := h
  rw [← ZMod.natCast_eq_zero_iff_even, natCast_intersectionNumber hZ hf, ← hbf]
  exact sum_coboundaryMap_pairReps hn hZ hb

/-- **Nonvanishing from one map**: if some map in general position has an odd number of
intersections over a mod 2 cycle of pairs of disjoint `n`-faces, the mod 2 van Kampen obstruction is
not zero. -/
theorem vanKampenClassModTwo_ne_zero (hn : 1 ≤ n)
    {Z : Finset (Finset (Fin (N + 1)) × Finset (Fin (N + 1)))} (hZ : IsPairCycle K n Z)
    {f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ} (hf : IsGP K ![n, n] f)
    (hodd : Odd (intersectionNumber Z f)) : vanKampenClassModTwo K n ≠ 0 :=
  fun h => Nat.not_even_iff_odd.2 hodd (even_intersectionNumber hn h hZ hf)

/-- **Nonembeddability from one map**: if some map `|K| → ℝ^{2n}` in general position has an odd
number of intersections over a mod 2 cycle of pairs of disjoint `n`-faces, then `|K|` does not embed
in `ℝ^{2n}`. -/
theorem not_injective_of_odd_intersectionNumber (hn : 1 ≤ n)
    {Z : Finset (Finset (Fin (N + 1)) × Finset (Fin (N + 1)))} (hZ : IsPairCycle K n Z)
    {f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ} (hf : IsGP K ![n, n] f)
    (hodd : Odd (intersectionNumber Z f)) (e : C(K.space, EuclideanSpace ℝ (Fin (2 * n)))) :
    ¬ Function.Injective e :=
  not_injective_of_vanKampenClass_ne_zero hn
    (vanKampenClass_ne_zero_of_modTwo (vanKampenClassModTwo_ne_zero hn hZ hf hodd)) e

end TopComb.VanKampen

end
