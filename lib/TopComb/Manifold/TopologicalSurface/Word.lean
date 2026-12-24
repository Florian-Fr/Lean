module

public import TopComb.Manifold.TopologicalSurface.QuotientSheets
public import TopComb.Manifold.Surface.A3Disks

/-!
# Polygons with some of their sides glued in pairs

A `TopComb.Surface.Word` describes a closed disc whose boundary circle is divided into `N` sides,
some of which are glued in pairs; the other sides are free. If all double covers of the quotient
`TopComb.Surface.Word.Space` are trivial, then paired sides are glued with opposite directions,
two pairs of sides are not linked on the circle (`TopComb.Surface.Word.unlinked`), and a pair of
sides does not separate two free sides (`TopComb.Surface.Word.not_separates`). So two consecutive
sides are glued to each other if there is a pair at all
(`TopComb.Surface.Word.exists_consecutive`).
-/

@[expose] public section

open Set Topology Function

noncomputable section

namespace TopComb.Surface

/-- A disc with `N` sides on its boundary circle, with a pairing of some of the sides. The sides are
numbered by `k < N`; the side `k` is free if `pair k = k`, and otherwise it is glued to the side
`pair k`, with reversed direction if `inv k`. -/
structure Word where
  /-- The number of sides. -/
  N : ℕ
  pos : 0 < N
  /-- The side glued to a side. -/
  pair : ℕ → ℕ
  /-- Whether the gluing reverses the direction. -/
  inv : ℕ → Bool
  pair_lt : ∀ k < N, pair k < N
  pair_pair : ∀ k < N, pair (pair k) = k
  inv_pair : ∀ k < N, inv (pair k) = inv k

namespace Word

variable (W : Word)

/-- The gluing of the paired sides. -/
def Rel (a b : Disk) : Prop :=
  ∃ k < W.N, W.pair k ≠ k ∧ ∃ τ ∈ Icc (0 : ℝ) 1, a = edgeDisk W.N k τ ∧
    b = edgeDisk W.N (W.pair k) (flipParam (W.inv k) τ)

/-- The disc with its paired sides glued. -/
def Space : Type := Quot W.Rel

instance : TopologicalSpace W.Space := inferInstanceAs (TopologicalSpace (Quot _))

variable {W}

theorem Rel.symm {a b : Disk} (h : W.Rel a b) : W.Rel b a := by
  obtain ⟨k, hk, hne, τ, hτ, rfl, rfl⟩ := h
  refine ⟨W.pair k, W.pair_lt k hk, ?_, flipParam (W.inv k) τ, flipParam_mem hτ, rfl, ?_⟩
  · rw [W.pair_pair k hk]; exact Ne.symm hne
  · rw [W.pair_pair k hk, W.inv_pair k hk, flipParam_flipParam]

/-- Two descriptions of a point of the boundary circle agree up to the choice of the side at a
corner. -/
theorem edgeDisk_eq_cases {m k k' : ℕ} (hk : k < m) (hk' : k' < m) {σ τ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) (h : edgeDisk m k σ = edgeDisk m k' τ) :
    k = k' ∧ σ = τ ∨ σ = 0 ∧ τ = 1 ∨ σ = 1 ∧ τ = 0 := by
  rcases hτ.1.eq_or_lt with h0 | h0
  · rcases hσ.1.eq_or_lt with h2 | h2
    · subst h0 h2
      have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have h3 : circPt ((k : ℝ) / m) = circPt ((k' : ℝ) / m) := by
        rw [← polarD_one, ← polarD_one]; simpa [edgeDisk, edgeTurn] using h
      have h4 := circPt_injOn 0 ⟨by positivity, by
          rw [zero_add, div_lt_one hm]; exact_mod_cast hk⟩ ⟨by positivity, by
          rw [zero_add, div_lt_one hm]; exact_mod_cast hk'⟩ h3
      rw [div_left_inj₀ hm.ne'] at h4
      exact .inl ⟨by exact_mod_cast h4, rfl⟩
    · rcases hσ.2.eq_or_lt with h3 | h3
      · exact .inr (.inr ⟨h3, h0.symm⟩)
      · obtain ⟨h4, h5⟩ := PolyComplex.edgeDisk_eq_edgeDisk hk' hk hτ ⟨h2, h3⟩ h.symm
        exact .inl ⟨h4.symm, h5.symm⟩
  · rcases hτ.2.eq_or_lt with h1 | h1
    · rcases hσ.1.eq_or_lt with h2 | h2
      · exact .inr (.inl ⟨h2.symm, h1⟩)
      · rcases hσ.2.eq_or_lt with h3 | h3
        · subst h1 h3
          have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
          have h3 : circPt (((k : ℝ) + 1) / m) = circPt (((k' : ℝ) + 1) / m) := by
            rw [← polarD_one, ← polarD_one]; simpa [edgeDisk, edgeTurn] using h
          obtain ⟨z, hz⟩ := circPt_eq_circPt_iff.1 h3
          rw [div_eq_iff hm.ne', add_mul, div_mul_cancel₀ _ hm.ne'] at hz
          have h4 : (k : ℤ) = k' + z * m := by
            have : (k : ℝ) = k' + z * m := by linarith
            exact_mod_cast this
          have h5 : z = 0 := by
            have hk2 : (k : ℤ) < m := by exact_mod_cast hk
            have hk3 : (k' : ℤ) < m := by exact_mod_cast hk'
            by_contra hz0
            rcases lt_or_gt_of_ne hz0 with h6 | h6
            · have : z * m ≤ -1 * m := mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
            · have : 1 * m ≤ z * m := mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
          rw [h5, zero_mul, add_zero] at h4
          exact .inl ⟨by exact_mod_cast h4, rfl⟩
        · obtain ⟨h4, h5⟩ := PolyComplex.edgeDisk_eq_edgeDisk hk' hk hτ ⟨h2, h3⟩ h.symm
          exact .inl ⟨h4.symm, h5.symm⟩
    · exact .inl (PolyComplex.edgeDisk_eq_edgeDisk hk hk' hσ ⟨h0, h1⟩ h)

/-- The classes of the gluing are finite. -/
theorem finite_class (a : Disk) : {b | Relation.EqvGen W.Rel a b}.Finite := by
  -- the points with parameter `τ` or `1 - τ` on some side
  let G : ℝ → Set Disk := fun τ =>
    (fun p : ℕ × ℝ => edgeDisk W.N p.1 p.2) '' (Iio W.N ×ˢ {τ, 1 - τ})
  have hG : ∀ τ, (G τ).Finite := fun τ => ((finite_Iio _).prod (toFinite _)).image _
  have hstep : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p p', W.Rel p p' → p ∈ G τ → p' ∈ G τ := by
    rintro τ hτ p p' ⟨k, hk, -, σ, hσ, rfl, rfl⟩ ⟨⟨k', σ'⟩, ⟨hk', hσ'⟩, h⟩
    have hσ'' : σ' = τ ∨ σ' = 1 - τ := hσ'
    have hσI : σ' ∈ Icc (0 : ℝ) 1 := by
      rcases hσ'' with rfl | rfl
      · exact hτ
      · exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    refine ⟨(W.pair k, flipParam (W.inv k) σ), ⟨W.pair_lt k hk, ?_⟩, rfl⟩
    have h1 : σ = τ ∨ σ = 1 - τ := by
      rcases edgeDisk_eq_cases hk' hk hσI hσ h with ⟨-, h1⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [← h1]
      · rcases hσ'' with h3 | h3
        · right; linarith
        · left; linarith
      · rcases hσ'' with h3 | h3
        · right; linarith
        · left; linarith
    change flipParam (W.inv k) σ = τ ∨ flipParam (W.inv k) σ = 1 - τ
    cases W.inv k
    · exact h1
    · rcases h1 with h1 | h1
      · right; rw [h1]; rfl
      · left; rw [h1]; simp
  have hall : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p p', Relation.EqvGen W.Rel p p' → (p ∈ G τ ↔ p' ∈ G τ) := by
    intro τ hτ p p' h
    induction h with
    | rel x y h => exact ⟨hstep τ hτ _ _ h, hstep τ hτ _ _ h.symm⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  by_cases ha : ‖(a : ℂ)‖ = 1
  · obtain ⟨k, hk, τ, hτ, rfl⟩ := exists_edgeDisk W.pos ha
    exact (hG τ).subset fun b hb => (hall τ hτ _ _ hb).1 ⟨(k, τ), ⟨hk, .inl rfl⟩, rfl⟩
  · have : ∀ p p', Relation.EqvGen W.Rel p p' → p = p' ∨ (‖(p : ℂ)‖ = 1 ∧ ‖(p' : ℂ)‖ = 1) := by
      intro p p' h
      induction h with
      | rel x y h =>
        obtain ⟨k, -, -, τ, -, rfl, rfl⟩ := h
        exact .inr ⟨norm_edgeDisk _ _ _, norm_edgeDisk _ _ _⟩
      | refl => exact .inl rfl
      | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
      | trans _ _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | h₁
        · exact ih₂
        · rcases ih₂ with rfl | h₂
          · exact .inr h₁
          · exact .inr ⟨h₁.1, h₂.2⟩
    exact (finite_singleton a).subset fun b hb => by
      rcases this _ _ hb with h | h
      · exact h.symm
      · exact absurd h.1 ha

/-! ### Functions on the corners -/

/-- The value on the open side `k` of the function on the disc made from the function `v` on the
corners. -/
def sideVal (W : Word) (v : ℕ → ZMod 2) (k : ℕ) : ZMod 2 :=
  if k < W.pair k then v k else if W.inv k then v (k + 1) else v k

/-- A function on the disc with the values `v` at the corners. -/
theorem exists_cornerFun (W : Word) (v : ℕ → ZMod 2) (hv : v W.N = v 0) : ∃ w : Disk → ZMod 2,
    ∀ k < W.N, w (edgeDisk W.N k 0) = v k ∧ w (edgeDisk W.N k 1) = v (k + 1) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, w (edgeDisk W.N k τ) = W.sideVal v k := by
  classical
  let P : Disk → ℕ × ℝ → Prop := fun z p =>
    p.1 < W.N ∧ p.2 ∈ Ico (0 : ℝ) 1 ∧ z = edgeDisk W.N p.1 p.2
  let w : Disk → ZMod 2 := fun z => if h : ∃ p, P z p then
    if h.choose.2 = 0 then v h.choose.1 else W.sideVal v h.choose.1 else 0
  have hw : ∀ k < W.N, ∀ τ ∈ Ico (0 : ℝ) 1, w (edgeDisk W.N k τ) =
      if τ = 0 then v k else W.sideVal v k := by
    intro k hk τ hτ
    have h : ∃ p, P (edgeDisk W.N k τ) p := ⟨(k, τ), hk, hτ, rfl⟩
    obtain ⟨h1, h2, h3⟩ := h.choose_spec
    have : k = h.choose.1 ∧ τ = h.choose.2 := by
      rcases edgeDisk_eq_cases hk h1 ⟨hτ.1, hτ.2.le⟩ ⟨h2.1, h2.2.le⟩ h3 with h4 | h4 | h4
      · exact h4
      · linarith [h2.2]
      · linarith [hτ.2]
    simp only [w, dite_eq_left h]
    rw [← this.1, ← this.2]
  have h0 : ∀ k < W.N, w (edgeDisk W.N k 0) = v k := fun k hk => by
    rw [hw k hk 0 ⟨le_rfl, one_pos⟩, ite_eq_left rfl]
  refine ⟨w, fun k hk => ⟨h0 k hk, ?_, fun τ hτ => ?_⟩⟩
  · rcases (show k + 1 ≤ W.N by omega).eq_or_lt with h | h
    · have : k = W.N - 1 := by omega
      rw [h, hv, this, edgeDisk_last W.pos, h0 0 W.pos]
    · rw [edgeDisk_one, h0 _ h]
  · rw [hw k hk τ ⟨hτ.1.le, hτ.2⟩, ite_eq_right hτ.1.ne']

theorem dist_edgeDisk (m k k' : ℕ) (b : Bool) (σ τ : ℝ) :
    dist (edgeDisk m k (flipParam b σ)) (edgeDisk m k (flipParam b τ)) =
      dist (edgeDisk m k' σ) (edgeDisk m k' τ) := by
  have h1 : ∀ s t : ℝ, ‖circ s - circ t‖ = ‖circ (s - t) - 1‖ := fun s t => by
    rw [show circ s - circ t = circ t * (circ (s - t) - 1) by
      rw [mul_sub, mul_one, ← circ_add]; congr 2; ring, norm_mul, norm_circ, one_mul]
  have h2 : ∀ x : ℝ, ‖circ (-x) - 1‖ = ‖circ x - 1‖ := fun x => by
    have h := h1 0 x
    rw [zero_sub, circ_zero, norm_sub_rev] at h
    exact h.symm
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  simp only [coe_edgeDisk]
  rw [h1, h1]
  cases b
  · congr 3; simp only [flipParam_false]; ring
  · rw [← h2]; congr 3; simp only [flipParam_true]; ring

/-- **Functions on the corners of a polygon without double covers.** Let `v` be a function on the
corners with values in `ℤ₂` such that `v c + v c'` is the same for both pairs of glued end points
`c`, `c'` of any two paired sides. If the space of the word has only trivial double covers, then `v`
has the same value at glued end points. -/
theorem corner_eq (hT : Cech.TrivialDoubleCoversOn (univ : Set W.Space)) (v : ℕ → ZMod 2)
    (hv : v W.N = v 0)
    (hc : ∀ k < W.N, W.pair k ≠ k →
      if W.inv k then v k + v (W.pair k + 1) = v (k + 1) + v (W.pair k)
      else v k + v (W.pair k) = v (k + 1) + v (W.pair k + 1)) {k : ℕ} (hk : k < W.N)
    (hne : W.pair k ≠ k) : v k = if W.inv k then v (W.pair k + 1) else v (W.pair k) := by
  obtain ⟨w, hw⟩ := exists_cornerFun W v hv
  -- the sum of the values at glued points is constant along a side
  let δ : ℕ → ZMod 2 := fun k => v k + if W.inv k then v (W.pair k + 1) else v (W.pair k)
  have hδ : ∀ k < W.N, W.pair k ≠ k → ∀ τ ∈ Icc (0 : ℝ) 1,
      w (edgeDisk W.N k τ) + w (edgeDisk W.N (W.pair k) (flipParam (W.inv k) τ)) = δ k := by
    intro k hk hne τ hτ
    have hk' := W.pair_lt k hk
    have hck := hc k hk hne
    have h1 := hw k hk
    have h2 := hw _ hk'
    rcases hτ.1.eq_or_lt with rfl | h0
    · rw [h1.1]
      simp only [δ]
      cases W.inv k
      · simp [h2.1]
      · simp [h2.2.1]
    rcases hτ.2.eq_or_lt with rfl | h1'
    · rw [h1.2.1]
      simp only [δ]
      cases hi : W.inv k <;> rw [hi] at hck
      · simp only [Bool.false_eq_true, ↓reduceIte] at hck
        simp [h2.2.1, hck]
      · simp only [↓reduceIte] at hck
        simp [h2.1, hck]
    · have h3 : flipParam (W.inv k) τ ∈ Ioo (0 : ℝ) 1 := by
        cases W.inv k
        · exact ⟨h0, h1'⟩
        · exact ⟨by simp; linarith, by simp; linarith⟩
      rw [h1.2.2 τ ⟨h0, h1'⟩, h2.2.2 _ h3]
      simp only [δ, sideVal, W.pair_pair k hk, W.inv_pair k hk]
      rcases lt_or_gt_of_ne hne with h4 | h4
      · rw [ite_eq_right (show ¬ k < W.pair k by omega), ite_eq_left h4]
        cases hi : W.inv k <;> rw [hi] at hck
        · simp
        · simp only [↓reduceIte] at hck ⊢
          rw [hck]
      · rw [ite_eq_left (show k < W.pair k from h4),
          ite_eq_right (show ¬ W.pair k < k by omega)]
  have : PreconnectedSpace Disk := Subtype.preconnectedSpace
    (convex_closedBall (0 : ℂ) 1).isPreconnected
  have := eq_of_trivialDoubleCoversOn_quot (R := W.Rel) (w := w) (fun _ _ h => h.symm)
    finite_class (fun q => ?_) hT ⟨k, hk, hne, 0, ⟨le_rfl, zero_le_one⟩, rfl, rfl⟩
  · rw [(hw k hk).1] at this
    rw [this]
    have h2 := hw _ (W.pair_lt k hk)
    cases W.inv k
    · simp [h2.1]
    · simp [h2.2.1]
  · -- points close to `q` lie only on sides through `q`
    have hcl : ∀ k, IsClosed (edgeDisk W.N k '' Icc 0 1) := fun k =>
      (isCompact_Icc.image (PolyComplex.continuous_edgeDisk W.N k)).isClosed
    obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ k < W.N, ∀ p ∈ edgeDisk W.N k '' Icc 0 1, dist p q < ε →
        q ∈ edgeDisk W.N k '' Icc 0 1 := by
      have : ∀ᶠ p in 𝓝 q, ∀ k ∈ Iio W.N, p ∈ edgeDisk W.N k '' Icc 0 1 →
          q ∈ edgeDisk W.N k '' Icc 0 1 := by
        refine (Filter.eventually_all_finite (finite_Iio W.N)).2 fun k _ => ?_
        by_cases h : q ∈ edgeDisk W.N k '' Icc 0 1
        · exact .of_forall fun _ _ => h
        · filter_upwards [(hcl k).isOpen_compl.mem_nhds h] with p hp hp'
          exact absurd hp' hp
      obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 this
      exact ⟨ε, hε, fun k hk p hp hd => h hd k hk hp⟩
    refine ⟨ε, hε, ?_⟩
    rintro _ hp p' ⟨k, hk, hne, τ, hτ, rfl, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := hε' k hk _ ⟨τ, hτ, rfl⟩ hp
    refine ⟨edgeDisk W.N (W.pair k) (flipParam (W.inv k) σ), ⟨k, hk, hne, σ, hσ, rfl, rfl⟩,
      (dist_edgeDisk _ _ _ _ _ _).le, ?_⟩
    rw [hδ k hk hne τ hτ, hδ k hk hne σ hσ]

/-! ### The combinatorics of the pairs -/

variable (hT : Cech.TrivialDoubleCoversOn (univ : Set W.Space))
include hT

/-- Paired sides are glued with opposite directions, and pairs of sides are not linked. -/
theorem unlinked {a m : ℕ} (ham : a < m) (hm : m < W.N) (h : W.pair a = m) :
    W.inv a = true ∧ ∀ k ∈ Ioo a m, W.pair k ∈ Ioo a m := by
  classical
  have ha : a < W.N := ham.trans hm
  have hma : W.pair m = a := by rw [← h, W.pair_pair a ha]
  let v : ℕ → ZMod 2 := fun k => if a < k ∧ k ≤ m then 1 else 0
  have h1 : ∀ k, a < k → k ≤ m → v k = 1 := fun k h h' => ite_eq_left ⟨h, h'⟩
  have h0 : ∀ k, k ≤ a ∨ m < k → v k = 0 := fun k h => ite_eq_right (by omega)
  have hstep : ∀ k, k ≠ a → k ≠ m → v k = v (k + 1) := by
    intro k hka hkm
    simp only [v]
    congr 1
    apply propext
    omega
  have hcyc : ∀ k < W.N, W.pair k ≠ k → if W.inv k then
      v k + v (W.pair k + 1) = v (k + 1) + v (W.pair k)
      else v k + v (W.pair k) = v (k + 1) + v (W.pair k + 1) := by
    intro k hk hne
    by_cases hka : k = a
    · subst hka
      rw [h, h0 k (.inl le_rfl), h0 (m + 1) (.inr (by omega)), h1 (k + 1) (by omega) (by omega),
        h1 m ham le_rfl]
      split_ifs <;> decide
    by_cases hkm : k = m
    · subst hkm
      rw [hma, h0 a (.inl le_rfl), h0 (k + 1) (.inr (by omega)), h1 (a + 1) (by omega) (by omega),
        h1 k ham le_rfl]
      split_ifs <;> decide
    · have hpa : W.pair k ≠ a := fun h' => hkm (by rw [← W.pair_pair k hk, h', h])
      have hpm : W.pair k ≠ m := fun h' => hka (by rw [← W.pair_pair k hk, h', hma])
      rw [← hstep k hka hkm, ← hstep _ hpa hpm]
      split_ifs <;> rfl
  have key := fun k hk hne => corner_eq (W := W) hT v (by
    rw [h0 _ (.inr hm), h0 0 (.inl (Nat.zero_le _))]) hcyc (k := k) hk hne
  constructor
  · by_contra hi
    have := key a ha (by omega)
    rw [ite_eq_right hi, h, h0 a (.inl le_rfl), h1 m ham le_rfl] at this
    exact absurd this (by decide)
  · intro k hk
    have hkN : k < W.N := hk.2.trans hm
    by_cases hne : W.pair k = k
    · rw [hne]; exact hk
    have hpa : W.pair k ≠ a := fun h' => by
      have : k = m := by rw [← W.pair_pair k hkN, h', h]
      have := hk.2; omega
    have hpm : W.pair k ≠ m := fun h' => by
      have : k = a := by rw [← W.pair_pair k hkN, h', hma]
      have := hk.1; omega
    have h2 := key k hkN hne
    rw [← hstep _ hpa hpm, ite_self, h1 k hk.1 hk.2.le] at h2
    by_contra h3
    rw [h0 (W.pair k) (by rw [mem_Ioo] at h3; omega)] at h2
    exact absurd h2 (by decide)

/-- A pair of sides does not separate two free sides. -/
theorem not_separates {a m f f' : ℕ} (h : W.pair a = m) (h1 : a < f) (h2 : f < m) (h3 : m < f')
    (h4 : f' < W.N) (hf : W.pair f = f) (hf' : W.pair f' = f') : False := by
  classical
  let v : ℕ → ZMod 2 := fun k => if f < k ∧ k ≤ f' then 1 else 0
  have hstep : ∀ k, k ≠ f → k ≠ f' → v k = v (k + 1) := by
    intro k hka hkm
    simp only [v]
    congr 1
    apply propext
    omega
  have := corner_eq (W := W) hT v (by
      simp only [v]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]) (fun k hk hne => by
    have hk1 : k ≠ f := fun h' => hne (h' ▸ hf)
    have hk2 : k ≠ f' := fun h' => hne (h' ▸ hf')
    have hp1 : W.pair k ≠ f := fun h' => hk1 (by rw [← W.pair_pair k hk, h', hf])
    have hp2 : W.pair k ≠ f' := fun h' => hk2 (by rw [← W.pair_pair k hk, h', hf'])
    rw [← hstep k hk1 hk2, ← hstep _ hp1 hp2]
    split_ifs <;> rfl) (k := a) (by omega) (by omega)
  rw [h, ← hstep m (by omega) (by omega), ite_self] at this
  simp only [v] at this
  rw [ite_eq_right (by omega), ite_eq_left (by omega)] at this
  exact absurd this (by decide)

/-- An interval of sides that is closed under the pairing contains a free side or two consecutive
sides glued to each other. -/
theorem exists_free_or_adjacent (n : ℕ) : ∀ a b : ℕ, b - a = n → a < b → b ≤ W.N →
    (∀ k, a ≤ k → k < b → a ≤ W.pair k ∧ W.pair k < b) →
      (∃ f, a ≤ f ∧ f < b ∧ W.pair f = f) ∨ ∃ k, a ≤ k ∧ k + 1 < b ∧ W.pair k = k + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn hab hb hcl
    by_cases hfree : W.pair a = a
    · exact .inl ⟨a, le_rfl, hab, hfree⟩
    obtain ⟨h1, h2⟩ := hcl a le_rfl hab
    by_cases hadj : W.pair a = a + 1
    · exact .inr ⟨a, le_rfl, hadj ▸ h2, hadj⟩
    have h3 := (unlinked hT (a := a) (m := W.pair a) (by omega) (by omega) rfl).2
    rcases ih (W.pair a - (a + 1)) (by omega) (a + 1) (W.pair a) rfl (by omega) (by omega)
      (fun k hk hk' => by
        have := h3 k ⟨by omega, hk'⟩
        exact ⟨this.1, this.2⟩) with ⟨f, h4, h5, h6⟩ | ⟨k, h4, h5, h6⟩
    · exact .inl ⟨f, by omega, by omega, h6⟩
    · exact .inr ⟨k, by omega, by omega, h6⟩

/-- If the side `0` is glued to another side, then there are two consecutive sides that are glued
to each other. -/
theorem exists_consecutive (h : W.pair 0 ≠ 0) :
    (∃ k, k + 1 < W.N ∧ W.pair k = k + 1) ∨ W.pair 0 + 1 = W.N := by
  have hj := W.pair_lt 0 W.pos
  obtain ⟨-, h1⟩ := unlinked hT (a := 0) (m := W.pair 0) (by omega) hj rfl
  by_cases h2 : W.pair 0 = 1
  · exact .inl ⟨0, by omega, h2⟩
  by_cases h3 : W.pair 0 + 1 = W.N
  · exact .inr h3
  left
  rcases exists_free_or_adjacent hT _ 1 (W.pair 0) rfl (by omega) hj.le (fun k hk hk' => by
    have := h1 k ⟨by omega, hk'⟩
    exact ⟨this.1, this.2⟩) with ⟨f, h4, h5, h6⟩ | ⟨k, h4, h5, h6⟩
  swap
  · exact ⟨k, by omega, h6⟩
  rcases exists_free_or_adjacent hT _ (W.pair 0 + 1) W.N rfl (by omega) le_rfl (fun k hk hk' => by
    refine ⟨?_, W.pair_lt k hk'⟩
    by_contra h7
    have h8 : W.pair k ≠ 0 := fun h' => by
      have := W.pair_pair k hk'
      rw [h'] at this; omega
    have h9 : W.pair k ≠ W.pair 0 := fun h' => by
      have := W.pair_pair k hk'
      rw [h', W.pair_pair 0 W.pos] at this; omega
    have := (h1 (W.pair k) ⟨by omega, by omega⟩).2
    rw [W.pair_pair k hk'] at this
    omega) with ⟨f', h7, h8, h9⟩ | ⟨k, h7, h8, h9⟩
  · exact (not_separates hT rfl (show 0 < f by omega) h5 (by omega) h8 h6 h9).elim
  · exact ⟨k, h8, h9⟩

end Word

end TopComb.Surface
