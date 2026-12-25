module

public import TopComb.Necklace.Alon
public import TopComb.Necklace.JoinModel
public import TopComb.Tverberg.ManyPartitions

@[expose] public section

/-!
# Many fair splittings of a necklace

The necklace theorem of A. Vučić and R. T. Živaljević, *Note on a conjecture of Sierksma*, Discrete
Comput. Geom. 9 (1993), 339–349 (after Theorem 2): for a prime `p` and `n` continuous measures on
`[0, 1]`, there are at least `(1/(p - 1)!) (p/2)^{(p - 1) n / 2}` fair splittings with `(p - 1) n`
cuts between `p` thieves, up to renaming the thieves.

A fair splitting consists of a cut sequence `t` with `N = (p - 1) n` cuts and a map `T` from the
`N + 1` pieces to the thieves, such that every thief receives the same amount of each measure.
Its *pattern* is the partition `{T⁻¹(i)}` of the set of pieces. `many_necklace_patterns` bounds the
number of patterns of fair splittings and `many_necklace_splittings` the number of fair splittings
`(t, {T⁻¹(i)})`.

The proof is that of `TopComb.ManyTverberg.many_tverberg_partitions`: the complexes `L_c` of that
file map to the configuration space of all splittings, and the Borsuk–Ulam theorem for `ℤ/p` gives a
fair splitting whose labels form a maximal face of `L_c`; double counting over all `c` gives the
bound.
-/

noncomputable section

open Finset AbstractSimplicialComplex TopologicalSpace TopComb.ManyTverberg

namespace TopComb.Necklace

variable {p n M : ℕ}

/-- The splitting with cuts `t` and labels `T` gives every thief the same amount of each measure. -/
def IsFair {N r : ℕ} (f : Fin n → ℝ → ℝ) (t : Fin (N + 2) → ℝ) (T : Fin (N + 1) → Fin r) : Prop :=
  IsCutSeq t ∧ ∀ k i i', classIncr (f k) t T i = classIncr (f k) t T i'

/-- The partition of the pieces into the sets of pieces of the thieves. -/
def pattern {N r : ℕ} (T : Fin (N + 1) → Fin r) : Finset (Finset (Fin (N + 1))) :=
  univ.image fun i => univ.filter fun v => T v = i

/-- The fair splittings between `r` thieves with `N` cuts, up to renaming the thieves. -/
def fairSplittings (r N : ℕ) (f : Fin n → ℝ → ℝ) :
    Set ((Fin (N + 2) → ℝ) × Finset (Finset (Fin (N + 1)))) :=
  {q | ∃ T : Fin (N + 1) → Fin r, IsFair f q.1 T ∧ pattern T = q.2}

/-- The labels `s` are the labels of a fair splitting. -/
def IsFairLabel {N : ℕ} (e : Cp p ≃ Fin p) (f : Fin n → ℝ → ℝ) (s : Fin (N + 1) → Cp p) : Prop :=
  ∃ t, IsFair f t (e ∘ s)

theorem IsFairLabel.mul {N : ℕ} {e : Cp p ≃ Fin p} {f : Fin n → ℝ → ℝ} {s : Fin (N + 1) → Cp p}
    (hs : IsFairLabel e f s) (a : Cp p) : IsFairLabel e f fun v => a * s v := by
  obtain ⟨t, ht, h⟩ := hs
  have key : ∀ k i, classIncr (f k) t (e ∘ fun v => a * s v) i =
      classIncr (f k) t (e ∘ s) (e (a⁻¹ * e.symm i)) := fun k i => by
    unfold classIncr
    refine sum_congr (filter_congr fun v _ => ?_) fun _ _ => rfl
    rw [Function.comp_apply, Function.comp_apply, e.injective.eq_iff, ← e.eq_symm_apply,
      eq_inv_mul_iff_mul_eq]
  exact ⟨t, ht, fun k i i' => by rw [key, key]; exact h _ _ _⟩

section Label

variable [Fact p.Prime]

/-- The support of a point of `L_c` lies in a maximal face of `L_c`. -/
theorem exists_inL_of_point (c : Fin M → Finset (Cp p)) (hc : ∀ m, (c m).card = 2)
    (x : (ManyTverberg.joinCx c hc).Realization) :
    ∃ s, InL c s ∧ ∀ v i, ((rowMap c hc).realizationMap x).1 ⟨v, i⟩ ≠ 0 → s v = i := by
  classical
  set R := (rowMap c hc).realizationMap
  -- The support of the point and its vertices.
  set τ := x.1.support
  have hτ : τ ∈ ManyTverberg.joinCx c hc := (ManyTverberg.joinCx c hc).support_mem x
  have hsupp (v : Fin (2 * M + 1)) (i : Cp p) (hv : (R x).1 ⟨v, i⟩ ≠ 0) :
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
  refine ⟨s, fun m => ?_, fun v i hv => ?_⟩
  · have h0 : (⟨2 * m, by omega⟩ : Fin (2 * M + 1)) = row m.castSucc 0 :=
      Fin.ext (by rw [row_castSucc]; simp)
    have h1 : (⟨2 * m + 1, by omega⟩ : Fin (2 * M + 1)) = row m.castSucc 1 :=
      Fin.ext (by rw [row_castSucc]; simp)
    rw [h0, h1, hs0, hs1, inv_mul_cancel_left]
    exact ha m
  · obtain ⟨y, hy, he⟩ := hsupp v i hv
    have := key y hy
    rwa [he] at this

/-- **A fair splitting in `L_c`**: the labels of some fair splitting form a maximal face of `L_c`.
-/
theorem exists_fair_inL (e : Cp p ≃ Fin p) (hN : n * (p - 1) = 2 * M) (c : Fin M → Finset (Cp p))
    (hc : ∀ m, (c m).card = 2) {f : Fin n → ℝ → ℝ}
    (hf : ∀ k, ContinuousOn (f k) (Set.Icc 0 1)) : ∃ s, IsFairLabel e f s ∧ InL c s := by
  classical
  have : Nontrivial (Cp p) := inferInstanceAs (Nontrivial (ZMod p))
  let _ := (ManyTverberg.joinCx c hc).realizationMulAction (Cp p)
  have := (ManyTverberg.joinCx c hc).continuousConstSMul_realization (Cp p)
  set L₀ := PFoldDeletedJoin.deletedJoinTwo (Cp p)
    (⊤ : AbstractSimplicialComplex (Fin (2 * M + 1)))
  let _ := L₀.realizationMulAction (Cp p)
  set R := (rowMap c hc).realizationMap with hRdef
  have hR (k : Cp p) (x : (ManyTverberg.joinCx c hc).Realization) : R (k • x) = k • R x :=
    SimplicialJoin.realizationMap_smul _ _ (rowMap c hc) (fun _ _ => rfl) k x
  have hidx : ((n * (p - 1) : ℕ) : WithBot ℕ∞) ≤
      GIndex.gIndex (Cp p) (ManyTverberg.joinCx c hc).Realization := by
    rw [hN]
    exact GIndex.natCast_le_gIndex_of_isConnBelow (ManyTverberg.isConnBelow_joinCx c hc)
  let z : (ManyTverberg.joinCx c hc).Realization → Fin p → Fin (2 * M + 1) → ℝ := fun x i v =>
    (R x).1 ⟨v, e.symm i⟩
  have hzJ : ∀ x, z x ∈ J p (2 * M) := fun x => by
    refine ⟨fun i v => Realization.nonneg _ (R x) _, ?_, fun i j hij => ?_⟩
    · have h := SimplicialJoin.sum_coords _ (R x)
      rw [Fintype.sum_sigma, sum_comm] at h
      rw [← h]
      exact Fintype.sum_equiv e.symm _ _ fun i => rfl
    · obtain ⟨s, -, hs⟩ := exists_inL_of_point c hc x
      refine disjoint_left.2 fun v hv hv' => hij (e.symm.injective ?_)
      have h1 : z x i v ≠ 0 := mem_supp.1 hv
      have h2 : z x j v ≠ 0 := mem_supp.1 hv'
      exact (hs v _ h1).symm.trans (hs v _ h2)
  have hzc : Continuous z := continuous_pi fun i => continuous_pi fun v =>
    (continuous_apply _).comp ((continuous_realization_coe _).comp R.continuous)
  have hzs : ∀ (k : Cp p) x i, joinTestMap f (z (k • x)) i =
      joinTestMap f (z x) (e (k⁻¹ * e.symm i)) := fun k x i => by
    let π : Equiv.Perm (Fin p) := (e.symm.trans (Equiv.mulLeft k)).trans e
    have h : z (k • x) = tupAct π (z x) := by
      funext i v
      change (R (k • x)).1 ⟨v, e.symm i⟩ = (R x).1 ⟨v, e.symm (e (k⁻¹ * e.symm i))⟩
      rw [hR, e.symm_apply_apply]
      exact SimplicialJoin.realization_smul_apply _ k (R x) _
    rw [h, joinTestMap_tupAct, tupAct_apply]
    rfl
  let F : C((ManyTverberg.joinCx c hc).Realization, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x => WithLp.toLp 2 (joinTestMap f (z x) (e 1)),
      (PiLp.continuous_toLp 2 _).comp ((continuous_apply (e 1)).comp
        ((continuousOn_joinTestMap hf).comp_continuous hzc hzJ))⟩
  obtain ⟨x, hx⟩ := CyclicIndex.exists_forall_smul_eq hidx F
  have hall : ∀ i, joinTestMap f (z x) i = joinTestMap f (z x) (e 1) := fun i => by
    have h1 : joinTestMap f (z ((e.symm i)⁻¹ • x)) (e 1) = joinTestMap f (z x) (e 1) :=
      congrArg WithLp.ofLp (hx (e.symm i)⁻¹)
    rw [hzs] at h1
    simpa using h1
  obtain ⟨s, hsL, hs⟩ := exists_inL_of_point c hc x
  have hcl : ∀ k i, classIncr (f k) (joinCuts (z x)) (e ∘ s) i = joinTestMap f (z x) i k := by
    intro k i
    rw [classIncr, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    have hz0 : ∀ j, e (s v) ≠ j → z x j v = 0 := fun j hj => by
      by_contra h
      exact hj (by rw [hs v _ h, e.apply_symm_apply])
    split_ifs with h
    · have : joinWeights (z x) v = z x i v :=
        sum_eq_single i (fun j _ hj => hz0 j fun h' => hj (h'.symm.trans h)) (by simp)
      rw [joinCuts_succ, this]
    · rw [hz0 i h, add_zero, sub_self]
  exact ⟨s, ⟨joinCuts (z x), joinCuts_isCutSeq (hzJ x), fun k i i' => by
    rw [hcl, hcl, hall i, hall i']⟩, hsL⟩

open Classical in
/-- **Double counting**: there are at least `p C(p, 2)^M / (p - 1)^M` labelings of fair splittings.
-/
theorem le_card_isFairLabel (e : Cp p ≃ Fin p) (hN : n * (p - 1) = 2 * M) {f : Fin n → ℝ → ℝ}
    (hf : ∀ k, ContinuousOn (f k) (Set.Icc 0 1)) :
    p * p.choose 2 ^ M ≤
      #{s : Fin (2 * M + 1) → Cp p | IsFairLabel e f s} * (p - 1) ^ M := by
  set P2 := powersetCard 2 (univ : Finset (Cp p))
  set Ch := Fintype.piFinset fun _ : Fin M => P2
  set A : Finset (Fin (2 * M + 1) → Cp p) := {s | IsFairLabel e f s}
  have h1 : ∑ _c ∈ Ch, p ≤ ∑ c ∈ Ch, #(A.filter (InL c)) := by
    refine sum_le_sum fun c hc => ?_
    have hc' (m : Fin M) : #(c m) = 2 := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hc m)).2
    obtain ⟨s, hfair, hin⟩ := exists_fair_inL e hN c hc' hf
    have hinj : Function.Injective fun k : Cp p => fun v => k * s v := fun k k' h =>
      mul_right_cancel (congrFun h 0)
    calc p = #(univ : Finset (Cp p)) := by rw [card_univ, Fintype.card_multiplicative, ZMod.card]
      _ = #(univ.image fun k : Cp p => fun v => k * s v) := (card_image_of_injective _ hinj).symm
      _ ≤ _ := card_le_card fun t ht => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ht
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hfair.mul k⟩, hin.mul k⟩
  have h2 : ∑ c ∈ Ch, #(A.filter (InL c)) = ∑ s ∈ A, #(Ch.filter fun c => InL c s) := by
    simp only [card_filter]
    exact sum_comm
  have h3 (s : Fin (2 * M + 1) → Cp p) : #(Ch.filter fun c => InL c s) = (p - 1) ^ M := by
    have : Ch.filter (fun c => InL c s) =
        Fintype.piFinset fun m => P2.filter (offset s m ∈ ·) := by
      ext c
      rw [Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
      simp only [Finset.mem_filter]
      exact ⟨fun h m => ⟨h.1 m, h.2 m⟩, fun h => ⟨fun m => (h m).1, fun m => (h m).2⟩⟩
    rw [this, Fintype.card_piFinset, prod_congr rfl fun m _ => card_pairs_mem (offset s m),
      prod_const, card_univ, Fintype.card_fin]
  have hCh : #Ch = p.choose 2 ^ M := by
    rw [Fintype.card_piFinset_const, card_powersetCard, card_univ, Fintype.card_multiplicative,
      ZMod.card]
  rw [h2, sum_congr rfl fun s _ => h3 s, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    hCh] at h1
  linarith

end Label

/-- Two labelings with the same pattern differ by a permutation of the thieves. -/
theorem exists_perm_of_pattern_eq {N r : ℕ} {T T' : Fin (N + 1) → Fin r}
    (h : pattern T = pattern T') : ∃ π : Equiv.Perm (Fin r), T' = π ∘ T := by
  classical
  have key : ∀ v w, T v = T w ↔ T' v = T' w := by
    have aux : ∀ {T T' : Fin (N + 1) → Fin r}, pattern T = pattern T' → ∀ v w, T v = T w →
        T' v = T' w := fun {T T'} h v w hvw => by
      have hv : (univ.filter fun u => T u = T v) ∈ pattern T' :=
        h ▸ Finset.mem_image_of_mem _ (mem_univ _)
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hv
      have h1 : v ∈ univ.filter fun u => T' u = i := by rw [hi]; simp
      have h2 : w ∈ univ.filter fun u => T' u = i := by rw [hi]; simp [hvw]
      rw [(mem_filter.1 h1).2, (mem_filter.1 h2).2]
    exact fun v w => ⟨aux h v w, aux h.symm v w⟩
  let φ : {i // i ∈ Set.range T} ≃ {i // i ∈ Set.range T'} := Equiv.ofBijective
    (fun i => ⟨T' i.2.choose, Set.mem_range_self _⟩)
    ⟨fun i j hij => Subtype.ext (by
      rw [← i.2.choose_spec, ← j.2.choose_spec]
      exact (key _ _).2 (congrArg Subtype.val hij)),
    fun ⟨_, v, rfl⟩ => ⟨⟨T v, v, rfl⟩, Subtype.ext
      ((key _ _).1 (Set.mem_range_self (f := T) v).choose_spec)⟩⟩
  refine ⟨φ.extendSubtype, funext fun v => ?_⟩
  rw [Function.comp_apply, φ.extendSubtype_apply_of_mem _ (Set.mem_range_self v)]
  exact ((key _ _).1 (Set.mem_range_self (f := T) v).choose_spec).symm

/-- Every pattern comes from at most `p!` labelings. -/
theorem card_isFairLabel_le {N : ℕ} (e : Cp p ≃ Fin p) (f : Fin n → ℝ → ℝ)
    (A : Finset (Fin (N + 1) → Cp p)) (hA : ∀ s ∈ A, IsFairLabel e f s) :
    #A ≤ p.factorial * (Prod.snd '' fairSplittings p N f).ncard := by
  classical
  have hfib : ∀ P ∈ A.image fun s => pattern (e ∘ s),
      #(A.filter fun s => pattern (e ∘ s) = P) ≤ p.factorial := by
    intro P hP
    obtain ⟨s₀, -, rfl⟩ := Finset.mem_image.1 hP
    calc #(A.filter fun s => pattern (e ∘ s) = pattern (e ∘ s₀))
        ≤ #(univ.image fun π : Equiv.Perm (Fin p) => e.symm ∘ π ∘ e ∘ s₀) :=
          card_le_card fun s hs => by
            obtain ⟨π, hπ⟩ := exists_perm_of_pattern_eq (mem_filter.1 hs).2.symm
            refine Finset.mem_image.2 ⟨π, mem_univ _, ?_⟩
            rw [← hπ, ← Function.comp_assoc, e.symm_comp_self, Function.id_comp]
      _ ≤ #(univ : Finset (Equiv.Perm (Fin p))) := card_image_le
      _ = p.factorial := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  refine (card_le_mul_card_image A _ hfib).trans (Nat.mul_le_mul_left _ ?_)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun P hP => ?_) (Set.toFinite _)
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (mem_coe.1 hP)
  obtain ⟨t, ht⟩ := hA s hs
  exact ⟨(t, _), ⟨_, ht, rfl⟩, rfl⟩

/-- **Many patterns of fair splittings** (after Theorem 2 of A. Vučić and R. T. Živaljević, *Note on
a conjecture of Sierksma*, 1993). Let `p` be a prime and let `f k`, `k < n`, be continuous functions
on `[0, 1]`, the cumulative functions of `n` measures. The fair splittings between `p` thieves with
`(p - 1) n` cuts have at least `(1/(p - 1)!) (p/2)^{(p - 1) n / 2}` different patterns, that is,
partitions of the set of the `(p - 1) n + 1` pieces into the shares of the thieves. -/
theorem many_necklace_patterns (hp : p.Prime) (f : Fin n → ℝ → ℝ)
    (hf : ∀ k, ContinuousOn (f k) (Set.Icc 0 1)) :
    1 / ((p - 1).factorial : ℝ) * ((p : ℝ) / 2) ^ ((((p - 1) * n : ℕ) : ℝ) / 2) ≤
      (Prod.snd '' fairSplittings p ((p - 1) * n) f).ncard := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have hlhs : 1 / ((2 - 1).factorial : ℝ) * (((2 : ℕ) : ℝ) / 2) ^
        ((((2 - 1) * n : ℕ) : ℝ) / 2) = 1 := by norm_num
    rw [hlhs]
    obtain ⟨t, ht, T, hT⟩ := splits (r := 2) (by norm_num) n f hf
    have : 0 < (Prod.snd '' fairSplittings 2 ((2 - 1) * n) f).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨_, (t, _), ⟨T, ⟨ht, hT⟩, rfl⟩, rfl⟩
    exact_mod_cast this
  obtain ⟨M, hM⟩ : ∃ M, (p - 1) * n = 2 * M := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k * n, by rw [hk]; simp; ring⟩
  rw [hM, show (((2 * M : ℕ) : ℝ) / 2) = (M : ℝ) by push_cast; ring, Real.rpow_natCast]
  have e : Cp p ≃ Fin p := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_multiplicative, ZMod.card])
  have hp2 := hp.two_le
  have h1 := le_card_isFairLabel e (by rw [mul_comm]; exact hM) hf
  have h2 := card_isFairLabel_le e f ({s | IsFairLabel e f s} : Finset (Fin (2 * M + 1) → Cp p))
    fun s hs => (mem_filter.1 hs).2
  set A := #({s | IsFairLabel e f s} : Finset (Fin (2 * M + 1) → Cp p))
  set P := (Prod.snd '' fairSplittings p (2 * M) f).ncard
  have h1' : (p : ℝ) * ((p : ℝ) * (p - 1) / 2) ^ M ≤ A * ((p : ℝ) - 1) ^ M := by
    have := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast [Nat.cast_choose_two, Nat.cast_sub (by omega : 1 ≤ p)] at this
    exact this
  have h2' : (A : ℝ) ≤ p * (p - 1).factorial * P := by
    have := (Nat.cast_le (α := ℝ)).mpr h2
    rw [← Nat.mul_factorial_pred (by omega : p ≠ 0)] at this
    push_cast at this
    exact this
  have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ M := pow_pos (by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith) M
  have h3 : (p : ℝ) * ((p : ℝ) / 2) ^ M ≤ A := by
    rw [show (p : ℝ) * (p - 1) / 2 = ((p : ℝ) / 2) * (p - 1) by ring, mul_pow, ← mul_assoc] at h1'
    exact le_of_mul_le_mul_right h1' hpos
  have hfac : (0 : ℝ) < (p - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hfac]
  refine le_of_mul_le_mul_left ?_ hp0
  calc (p : ℝ) * ((p : ℝ) / 2) ^ M ≤ A := h3
    _ ≤ p * (p - 1).factorial * P := h2'
    _ = p * (P * (p - 1).factorial) := by ring

/-- **Many fair splittings** (after Theorem 2 of A. Vučić and R. T. Živaljević, *Note on a
conjecture of Sierksma*, 1993). If a necklace has only finitely many fair splittings between `p`
thieves with `(p - 1) n` cuts, as a generic necklace does, their number up to renaming the thieves
is at least `(1/(p - 1)!) (p/2)^{(p - 1) n / 2}`. -/
theorem many_necklace_splittings (hp : p.Prime) (f : Fin n → ℝ → ℝ)
    (hf : ∀ k, ContinuousOn (f k) (Set.Icc 0 1))
    (hfin : (fairSplittings p ((p - 1) * n) f).Finite) :
    1 / ((p - 1).factorial : ℝ) * ((p : ℝ) / 2) ^ ((((p - 1) * n : ℕ) : ℝ) / 2) ≤
      (fairSplittings p ((p - 1) * n) f).ncard :=
  (many_necklace_patterns hp f hf).trans (by exact_mod_cast Set.ncard_image_le hfin)

end TopComb.Necklace
