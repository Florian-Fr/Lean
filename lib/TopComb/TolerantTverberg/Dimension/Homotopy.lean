module

public import TopComb.TolerantTverberg.Dimension.HomotopySign

/-!
# Finite sequences of finger moves (proof of Lemma B.3)

The statement `HomotopyStmt` is derived from the statement `FingerStmt` on one finger move.

* `concatHom G₁ G₂`: first `G₁`, then `G₂`, each with double speed. `IsCrossingHomotopy.concat` and
  `crossNum_concatHom`: the concatenation of homotopies with transverse crossings at barycenters is
  one again, and the numbers of crossings add up.
* `orbitSign`: the sign `ε(U)`. Every unordered `r`-tuple of facets has a chosen order `U₀`, and
  `ε(U)` is the sign `twist` of the permutation that takes `U₀` to `U`.
* `homotopyStmt`: the set of the `z` that occur is closed under addition and contains `0` and the
  functions `± 1` at one unordered tuple, `0` elsewhere, so it contains every `z`.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset TopComb Topology

namespace TopComb.TolerantTverberg.Dimension

variable {r N d e s : ℕ}

/-! ### Concatenation -/

/-- The homotopy that runs through `G₁` for `t ≤ 1/2` and through `G₂` afterwards. -/
def concatHom (G₁ G₂ : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ :=
  fun t => if t ≤ 1 / 2 then G₁ (2 * t) else G₂ (2 * t - 1)

variable {G G₁ G₂ : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ}

theorem concatHom_of_le {t : ℝ} (ht : t ≤ 1 / 2) : concatHom G₁ G₂ t = G₁ (2 * t) :=
  ite_eq_left ht

theorem concatHom_of_lt {t : ℝ} (ht : 1 / 2 < t) : concatHom G₁ G₂ t = G₂ (2 * t - 1) :=
  ite_eq_right ht.not_ge

/-- The concatenation of a homotopy from `f` to `g` and one from `g` to `h` is a homotopy from `f`
to `h`. -/
theorem isHomotopyOn_concatHom {K : Cx N} {f g h : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (h₁ : IsHomotopyOn K G₁ f g) (h₂ : IsHomotopyOn K G₂ g h) :
    IsHomotopyOn K (concatHom G₁ G₂) f h := by
  refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hK : IsClosed K.space := K.isCompact_space.isClosed
    have hU : Set.Icc (0 : ℝ) 1 ×ˢ K.space =
        Set.Icc (0 : ℝ) (1 / 2) ×ˢ K.space ∪ Set.Icc (1 / 2 : ℝ) 1 ×ˢ K.space := by
      rw [← Set.union_prod, Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod hK) (isClosed_Icc.prod hK)
    · have hc : ContinuousOn (fun q : ℝ × (Fin (N + 1) → ℝ) => G₁ (2 * q.1) q.2)
          (Set.Icc (0 : ℝ) (1 / 2) ×ˢ K.space) :=
        h₁.1.comp (f := fun q : ℝ × (Fin (N + 1) → ℝ) => (2 * q.1, q.2)) (by fun_prop)
          fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
      exact hc.congr fun q hq => by rw [concatHom_of_le hq.1.2]
    · have hc : ContinuousOn (fun q : ℝ × (Fin (N + 1) → ℝ) => G₂ (2 * q.1 - 1) q.2)
          (Set.Icc (1 / 2 : ℝ) 1 ×ˢ K.space) :=
        h₂.1.comp (f := fun q : ℝ × (Fin (N + 1) → ℝ) => (2 * q.1 - 1, q.2)) (by fun_prop)
          fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
      refine hc.congr fun q hq => ?_
      rcases hq.1.1.eq_or_lt with ht | ht
      · dsimp only
        rw [concatHom_of_le ht.symm.le, ← ht, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self,
          h₁.2.2 hq.2, h₂.2.1 hq.2]
      · rw [concatHom_of_lt ht]
  · rw [concatHom_of_le (by norm_num), mul_zero]
    exact h₁.2.1 hp
  · rw [concatHom_of_lt (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact h₂.2.2 hp

/-- The `r`-fold points of a concatenation, if the second homotopy starts without `r`-fold
points. -/
theorem homInterPts_concatHom {U : Fin r → Finset (Fin (N + 1))}
    (h₂ : interPts (G₂ 0) U = ∅) :
    homInterPts (concatHom G₁ G₂) U =
      (fun p => (p.1 / 2, p.2)) '' homInterPts G₁ U ∪
        (fun p => ((p.1 + 1) / 2, p.2)) '' homInterPts G₂ U := by
  ext ⟨t, x⟩
  simp only [homInterPts, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq,
    Prod.exists]
  constructor
  · rintro ⟨⟨ht0, ht1⟩, hx⟩
    rcases le_or_gt t (1 / 2) with ht | ht
    · rw [concatHom_of_le ht] at hx
      exact Or.inl ⟨2 * t, x, ⟨⟨by linarith, by linarith⟩, hx⟩, by ring, rfl⟩
    · rw [concatHom_of_lt ht] at hx
      exact Or.inr ⟨2 * t - 1, x, ⟨⟨by linarith, by linarith⟩, hx⟩, by ring, rfl⟩
  · rintro (⟨u, y, ⟨⟨hu0, hu1⟩, hy⟩, rfl, rfl⟩ | ⟨u, y, ⟨⟨hu0, hu1⟩, hy⟩, rfl, rfl⟩)
    · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [concatHom_of_le (by linarith), show 2 * (u / 2) = u by ring]
      exact hy
    · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      have hu : 0 < u := by
        refine lt_of_le_of_ne hu0 fun h => ?_
        rw [← h, h₂] at hy
        exact hy
      rw [concatHom_of_lt (by linarith), show 2 * ((u + 1) / 2) - 1 = u by ring]
      exact hy

theorem eventually_concatHom_left {t : ℝ} (ht : t < 1) :
    ∀ᶠ u in 𝓝 (t / 2), concatHom G₁ G₂ u = G₁ (2 * u + 0) := by
  filter_upwards [Iio_mem_nhds (show t / 2 < 1 / 2 by linarith)] with u hu
  rw [concatHom_of_le (le_of_lt hu), add_zero]

theorem eventually_concatHom_right {t : ℝ} (ht : 0 < t) :
    ∀ᶠ u in 𝓝 ((t + 1) / 2), concatHom G₁ G₂ u = G₂ (2 * u + -1) := by
  filter_upwards [Ioi_mem_nhds (show 1 / 2 < (t + 1) / 2 by linarith)] with u hu
  rw [concatHom_of_lt hu, sub_eq_add_neg]

/-- A homotopy whose `r`-fold points on `U` are transverse crossings has none at the ends. -/
theorem interPts_eq_empty_of_crossing {U : Fin r → Finset (Fin (N + 1))}
    (h : ∀ p ∈ homInterPts G U, IsTransverseCrossing G U p) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht' : t ∉ Set.Ioo (0 : ℝ) 1) : interPts (G t) U = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun x hx => ht' (h (t, x) ⟨ht, hx⟩).1

section Concat

variable {f g h : (Fin (N + 1) → ℝ) → Fin e → ℝ} {G₁ G₂ : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ}

theorem IsCrossingHomotopy.homInterPts_concatHom (h₂ : IsCrossingHomotopy r s g h G₂)
    {U : Fin r → Finset (Fin (N + 1))} (hU : IsTuple s U) :
    homInterPts (concatHom G₁ G₂) U =
      (fun p => (p.1 / 2, p.2)) '' homInterPts G₁ U ∪
        (fun p => ((p.1 + 1) / 2, p.2)) '' homInterPts G₂ U :=
  Dimension.homInterPts_concatHom
    (interPts_eq_empty_of_crossing (fun p hp => (h₂.crossing U hU p hp).2) (by simp) (by simp))

/-- The concatenation of homotopies with transverse crossings at barycenters is one again. -/
theorem IsCrossingHomotopy.concat (h₁ : IsCrossingHomotopy r s f g G₁)
    (h₂ : IsCrossingHomotopy r s g h G₂) : IsCrossingHomotopy r s f h (concatHom G₁ G₂) where
  isHomotopyOn := isHomotopyOn_concatHom h₁.isHomotopyOn h₂.isHomotopyOn
  finite U hU := by
    rw [h₂.homInterPts_concatHom hU]
    exact ((h₁.finite U hU).image _).union ((h₂.finite U hU).image _)
  crossing U hU p hp := by
    rw [h₂.homInterPts_concatHom hU] at hp
    rcases hp with ⟨⟨t, x⟩, hq, rfl⟩ | ⟨⟨t, x⟩, hq, rfl⟩
    · obtain ⟨hb, hT⟩ := h₁.crossing U hU _ hq
      have ht := hT.1
      refine ⟨hb, IsTransverseCrossing.of_eventually_time (a := 2) (b := 0) ?_ two_pos
        (eventually_concatHom_left ht.2) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      rwa [show 2 * (t / 2) + 0 = t by ring]
    · obtain ⟨hb, hT⟩ := h₂.crossing U hU _ hq
      have ht := hT.1
      refine ⟨hb, IsTransverseCrossing.of_eventually_time (a := 2) (b := -1) ?_ two_pos
        (eventually_concatHom_right ht.1) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      rwa [show 2 * ((t + 1) / 2) + -1 = t by ring]

/-- The numbers of crossings add up. -/
theorem crossNum_concatHom (h₁ : IsCrossingHomotopy r s f g G₁)
    (h₂ : IsCrossingHomotopy r s g h G₂) {U : Fin r → Finset (Fin (N + 1))} (hU : IsTuple s U) :
    crossNum (concatHom G₁ G₂) U = crossNum G₁ U + crossNum G₂ U := by
  have hi₁ : Function.Injective fun p : ℝ × (Fin r → Fin (N + 1) → ℝ) => (p.1 / 2, p.2) :=
    fun p q h => Prod.ext (by have := (Prod.mk.inj h).1; linarith) (Prod.mk.inj h).2
  have hi₂ : Function.Injective fun p : ℝ × (Fin r → Fin (N + 1) → ℝ) => ((p.1 + 1) / 2, p.2) :=
    fun p q h => Prod.ext (by have := (Prod.mk.inj h).1; linarith) (Prod.mk.inj h).2
  unfold crossNum
  rw [h₂.homInterPts_concatHom hU, finsum_mem_union ?_ ((h₁.finite U hU).image _)
    ((h₂.finite U hU).image _), finsum_mem_image hi₁.injOn, finsum_mem_image hi₂.injOn]
  · congr 1
    · refine finsum_mem_congr rfl fun p hp => ?_
      rw [crossSign_of_eventually_time (a := 2) (b := 0) two_pos
        (eventually_concatHom_left (h₁.crossing U hU p hp).2.1.2),
        show 2 * (p.1 / 2) + 0 = p.1 by ring]
    · refine finsum_mem_congr rfl fun p hp => ?_
      rw [crossSign_of_eventually_time (a := 2) (b := -1) two_pos
        (eventually_concatHom_right (h₂.crossing U hU p hp).2.1.1),
        show 2 * ((p.1 + 1) / 2) + -1 = p.1 by ring]
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    have h1 := (h₁.crossing U hU p hp).2.1.2
    have h2 := (h₂.crossing U hU q hq).2.1.1
    have h3 : (q.1 + 1) / 2 = p.1 / 2 := (Prod.mk.inj h).1
    linarith

end Concat

/-- The constant homotopy, for a map without `r`-fold points on tuples of facets. -/
theorem isCrossingHomotopy_const {f : (Fin (N + 1) → ℝ) → Fin e → ℝ}
    (hf : ContinuousOn f (skelCard N s).space)
    (h : ∀ U : Fin r → Finset (Fin (N + 1)), IsTuple s U → interPts f U = ∅) :
    IsCrossingHomotopy r s f f (fun _ => f) ∧
      ∀ U : Fin r → Finset (Fin (N + 1)), IsTuple s U → crossNum (fun _ => f) U = 0 := by
  have h0 : ∀ U : Fin r → Finset (Fin (N + 1)), IsTuple s U →
      homInterPts (fun _ => f) U = ∅ := fun U hU =>
    Set.eq_empty_iff_forall_notMem.2 fun p hp => by
      have := hp.2
      rw [h U hU] at this
      exact this
  refine ⟨⟨⟨hf.comp continuous_snd.continuousOn fun q hq => hq.2, fun _ _ => rfl,
    fun _ _ => rfl⟩, fun U hU => ?_, fun U hU p hp => ?_⟩, fun U hU => ?_⟩
  · rw [h0 U hU]
    exact Set.finite_empty
  · rw [h0 U hU] at hp
    exact hp.elim
  · rw [crossNum, h0 U hU, finsum_mem_empty]

/-! ### Unordered tuples -/

/-- The entries of a tuple of pairwise disjoint nonempty sets are distinct. -/
theorem IsTuple.injective {m : ℕ} (hm : 1 ≤ m) {U : Fin r → Finset (Fin (N + 1))}
    (hU : IsTuple m U) : Function.Injective U := by
  intro i j hij
  by_contra hne
  have h : Disjoint (U i) (U j) := hU.2 hne
  rw [← hij, disjoint_self_iff_empty] at h
  have := hU.1 i
  rw [h, card_empty] at this
  omega

theorem image_tupAct (π : Equiv.Perm (Fin r)) (U : Fin r → Finset (Fin (N + 1))) :
    univ.image (tupAct π U) = univ.image U := by
  ext a
  simp only [mem_image, mem_univ, true_and, tupAct_apply]
  exact ⟨fun ⟨i, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨π i, by simpa using h⟩⟩

/-- Two tuples with the same entries differ by a permutation. -/
theorem IsTuple.exists_tupAct_eq {m : ℕ} (hm : 1 ≤ m) {U U' : Fin r → Finset (Fin (N + 1))}
    (hU' : IsTuple m U') (h : univ.image U = univ.image U') :
    ∃ π : Equiv.Perm (Fin r), tupAct π U = U' := by
  have h1 : ∀ i, ∃ j, U j = U' i := fun i => by
    have : U' i ∈ univ.image U := h ▸ mem_image_of_mem _ (mem_univ i)
    simpa using this
  choose φ hφ using h1
  have hinj : Function.Injective φ := fun i j hij =>
    hU'.injective hm (by rw [← hφ i, ← hφ j, hij])
  refine ⟨(Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hinj)).symm, funext fun i => ?_⟩
  rw [tupAct_apply, Equiv.symm_symm, Equiv.ofBijective_apply, hφ]

open scoped Classical in
/-- An order of the unordered tuple `Q`, if `Q` consists of the entries of a tuple of pairwise
disjoint sets of `s` vertices. -/
def orderOf (r s : ℕ) (Q : Finset (Finset (Fin (N + 1)))) : Fin r → Finset (Fin (N + 1)) :=
  if h : ∃ U : Fin r → Finset (Fin (N + 1)), IsTuple s U ∧ univ.image U = Q then h.choose
  else fun _ => ∅

theorem orderOf_spec {U : Fin r → Finset (Fin (N + 1))} (hU : IsTuple s U) :
    IsTuple s (orderOf r s (univ.image U)) ∧
      univ.image (orderOf r s (univ.image U)) = univ.image U := by
  have h : ∃ U' : Fin r → Finset (Fin (N + 1)), IsTuple s U' ∧ univ.image U' = univ.image U :=
    ⟨U, hU, rfl⟩
  simp only [orderOf, h, dite_true]
  exact h.choose_spec

open scoped Classical in
/-- The sign `ε(U)`: the sign `twist` of a permutation that takes the chosen order of the entries of
`U` to `U`. -/
def orbitSign (e s : ℕ) (U : Fin r → Finset (Fin (N + 1))) : ℤ :=
  if h : ∃ π : Equiv.Perm (Fin r), tupAct π (orderOf r s (univ.image U)) = U then
    twist e h.choose (orderOf r s (univ.image U))
  else 1

theorem orbitSign_eq_one_or (e s : ℕ) (U : Fin r → Finset (Fin (N + 1))) :
    orbitSign e s U = 1 ∨ orbitSign e s U = -1 := by
  unfold orbitSign
  split_ifs
  · exact twist_eq_one_or _ _ _
  · exact Or.inl rfl

/-- The number of crossings on a tuple is `ε(U)` times that on the chosen order of its entries. -/
theorem crossNum_eq_orbitSign_mul (hs : 1 ≤ s) (G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ)
    {U : Fin r → Finset (Fin (N + 1))} (hU : IsTuple s U) :
    crossNum G U = orbitSign e s U * crossNum G (orderOf r s (univ.image U)) := by
  have h := hU.exists_tupAct_eq hs (orderOf_spec hU).2
  have h' := crossNum_tupAct G h.choose (orderOf r s (univ.image U))
  rw [h.choose_spec] at h'
  simp only [orbitSign, h, dite_true]
  exact h'

/-! ### Prescribed numbers of crossings -/

/-- One finger move, as a homotopy with crossings at barycenters: for the unordered tuple `Q` and
`σ = ±1` it has `ε(U) σ` crossings on the tuples `U` with entries `Q`, and none on the others. -/
theorem exists_isCrossingHomotopy_single (hs : 1 ≤ s) (H : FingerStmt r s e)
    {f : (Fin (N + 1) → ℝ) → Fin e → ℝ} (hf : IsGP (skelCard N s) (ddH r s) f)
    {U₀ : Fin r → Finset (Fin (N + 1))} (hU₀ : IsTuple s U₀) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ (g : (Fin (N + 1) → ℝ) → Fin e → ℝ) (G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ),
      IsGP (skelCard N s) (ddH r s) g ∧ IsCrossingHomotopy r s f g G ∧
      ∀ U : Fin r → Finset (Fin (N + 1)), IsTuple s U →
        crossNum G U = orbitSign e s U *
          (Pi.single (univ.image U₀) σ : Finset (Finset (Fin (N + 1))) → ℤ) (univ.image U) := by
  set V := orderOf r s (univ.image U₀) with hV
  obtain ⟨hVt, hVi⟩ := orderOf_spec hU₀
  obtain ⟨g, G, hg, hG, h0, t, ht, hT, hsign⟩ := H N f hf V hVt σ hσ
  -- the points on the permutations of `V`
  have hperm : ∀ π : Equiv.Perm (Fin r), homInterPts G (tupAct π V) =
      {(t, fun i => bary (tupAct π V i))} := fun π => by
    rw [homInterPts_tupAct, ht, Set.image_singleton]
    rfl
  refine ⟨g, G, hg, ⟨hG, fun U hU => ?_, fun U hU p hp => ?_⟩, fun U hU => ?_⟩
  · by_cases h : ∃ π : Equiv.Perm (Fin r), tupAct π V = U
    · obtain ⟨π, rfl⟩ := h
      rw [hperm]
      exact Set.finite_singleton _
    · rw [h0 U hU (not_exists.1 h)]
      exact Set.finite_empty
  · by_cases h : ∃ π : Equiv.Perm (Fin r), tupAct π V = U
    · obtain ⟨π, rfl⟩ := h
      rw [hperm, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨rfl, hT.tupAct π⟩
    · rw [h0 U hU (not_exists.1 h)] at hp
      exact hp.elim
  · by_cases h : univ.image U = univ.image U₀
    · rw [crossNum_eq_orbitSign_mul hs G hU, h, ← hV, Pi.single_eq_same, crossNum, ht,
        finsum_mem_singleton, hsign]
    · rw [Pi.single_eq_of_ne h, mul_zero, crossNum, h0 U hU fun π hπ => h ?_, finsum_mem_empty]
      rw [← hπ, image_tupAct, hVi]

/-- **Prescribed numbers of crossings.** For `r s = (r - 1) (e + 1)` the statement `HomotopyStmt`
follows from the statement `FingerStmt` on one finger move. -/
theorem homotopyStmt (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r * s = (r - 1) * (e + 1))
    (H : FingerStmt r s e) : HomotopyStmt r s e := by
  intro N
  refine ⟨orbitSign e s, orbitSign_eq_one_or e s, ?_⟩
  -- the property of `z`, for all `f`
  let P : (Finset (Finset (Fin (N + 1))) → ℤ) → Prop := fun z =>
    ∀ f : (Fin (N + 1) → ℝ) → Fin e → ℝ, IsGP (skelCard N s) (ddH r s) f →
      ∃ (g : (Fin (N + 1) → ℝ) → Fin e → ℝ) (G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ),
        IsGP (skelCard N s) (ddH r s) g ∧ IsCrossingHomotopy r s f g G ∧
        ∀ U : Fin r → Finset (Fin (N + 1)), IsTuple s U →
          crossNum G U = orbitSign e s U * z (univ.image U)
  suffices hP : ∀ z, P z from fun f hf z => hP z f hf
  have hzero : ∀ z : Finset (Finset (Fin (N + 1))) → ℤ,
      (∀ U : Fin r → Finset (Fin (N + 1)), IsTuple s U → z (univ.image U) = 0) → P z := by
    intro z hz f hf
    obtain ⟨h1, h2⟩ := isCrossingHomotopy_const (r := r) hf.2.1 fun U hU =>
      interPts_eq_empty_of_isGP hr hs hrs hf (fun i => (hU.1 i).le) hU.2
    exact ⟨f, _, hf, h1, fun U hU => by rw [h2 U hU, hz U hU, mul_zero]⟩
  have hadd : ∀ z w, P z → P w → P (z + w) := by
    intro z w hz hw f hf
    obtain ⟨g, G₁, hg, hG₁, h1⟩ := hz f hf
    obtain ⟨h, G₂, hh, hG₂, h2⟩ := hw g hg
    refine ⟨h, concatHom G₁ G₂, hh, hG₁.concat hG₂, fun U hU => ?_⟩
    rw [crossNum_concatHom hG₁ hG₂ hU, h1 U hU, h2 U hU, Pi.add_apply, mul_add]
  have hunit : ∀ Q, ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → P (Pi.single Q σ) := by
    intro Q σ hσ
    by_cases hQ : ∃ U : Fin r → Finset (Fin (N + 1)), IsTuple s U ∧ univ.image U = Q
    · obtain ⟨U₀, hU₀, rfl⟩ := hQ
      exact fun f hf => exists_isCrossingHomotopy_single hs H hf hU₀ hσ
    · exact hzero _ fun U hU => Pi.single_eq_of_ne (fun h => hQ ⟨U, hU, h⟩) _
  have hP0 : P 0 := hzero 0 fun _ _ => rfl
  have hsingle : ∀ Q, ∀ n : ℤ, P (Pi.single Q n) := by
    intro Q n
    induction n using Int.induction_on with
    | zero => rwa [Pi.single_zero]
    | succ i ih => rw [Pi.single_add]; exact hadd _ _ ih (hunit Q 1 (Or.inl rfl))
    | pred i ih =>
      rw [sub_eq_add_neg, Pi.single_add]
      exact hadd _ _ ih (hunit Q (-1) (Or.inr rfl))
  intro z
  rw [← Finset.univ_sum_single z]
  exact Finset.sum_induction _ P hadd hP0 fun Q _ => hsingle Q _

/-- Prescribed numbers of crossings in dimension `d = r k = e + 1` with `s = (r - 1) k`, for `r ≥ 2`
and `k ≥ 1`. -/
theorem homotopyStmt_of_le {k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (he : r * k = e + 1)
    (H : FingerStmt r ((r - 1) * k) e) : HomotopyStmt r ((r - 1) * k) e :=
  homotopyStmt (by omega) (Nat.mul_pos (by omega) hk) (by rw [← he]; ring) H

end TopComb.TolerantTverberg.Dimension
