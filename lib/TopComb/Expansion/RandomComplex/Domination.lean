module

public import TopComb.Expansion.RandomComplex.Basic
public import Mathlib.Analysis.MeanInequalities

/-!
# Partial domination in uniform hypergraphs

Let `F` be a set of `m` faces with `k` vertices in a vertex set with `n` elements. Two faces are
neighbours if they have `k - 1` common vertices. If the coboundary of `F` is small, then most faces
of `F` have many neighbours in `F`, and a small subfamily `S` of `F` has most of `F` as neighbours.
This is Claim 3.2 of R. Meshulam and N. Wallach, *Homological connectivity of random k-dimensional
complexes* (arXiv:math/0609773), here with the bound `|F ∖ Γ(S)| ≤ ε m + β / (n - k)`.

* `faceNbrs k s`: the neighbours of a face; `card_faceNbrs_le`: there are at most `n k`;
* `privateVertices F s`: the vertices `v` for which `s` is the only face of `F` in `s ∪ {v}`;
  `sum_card_privateVertices_le`: their number is at most the size of the coboundary of `F`;
  `card_le_privateVertices_add`: `n ≤ k + #(private vertices) + #(neighbours in F)`;
* `card_mul_le_card_cobdSupport_add`: a small set `F` has a large coboundary,
  `|δF| ≥ m (n - k - m + 1)`;
* `exists_dominating`: for `t ≥ m log(1/ε) / (n - k)` there are `t` faces of `F` such that all but
  `ε m + β / (n - k)` of the faces of `F` are neighbours of one of them.

The proof of `exists_dominating` averages over all sequences of `t` faces of `F`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Expansion

variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

/-- The faces with `k` vertices that have `k - 1` vertices in common with `s`. -/
def faceNbrs (k : ℕ) (s : Finset α) : Finset (Finset α) :=
  (univ.powersetCard k).filter fun t => #(t ∩ s) + 1 = k

theorem mem_faceNbrs {s t : Finset α} : t ∈ faceNbrs k s ↔ #t = k ∧ #(t ∩ s) + 1 = k := by
  simp [faceNbrs]

theorem mem_faceNbrs_comm {s t : Finset α} (hs : #s = k) (ht : #t = k) :
    t ∈ faceNbrs k s ↔ s ∈ faceNbrs k t := by
  rw [mem_faceNbrs, mem_faceNbrs, Finset.inter_comm]
  exact ⟨fun h => ⟨hs, h.2⟩, fun h => ⟨ht, h.2⟩⟩

theorem card_faceNbrs_le {s : Finset α} (hs : #s = k) :
    #(faceNbrs k s) ≤ Fintype.card α * k := by
  have h1 : faceNbrs k s ⊆ (univ ×ˢ s).image fun q : α × α => insert q.1 (s.erase q.2) := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_faceNbrs.1 ht
    obtain ⟨u, hu, hu'⟩ := Finset.exists_eq_insert_iff.2
      ⟨(Finset.inter_subset_right : t ∩ s ⊆ s), by rw [h2, hs]⟩
    obtain ⟨v, hv, hv'⟩ := Finset.exists_eq_insert_iff.2
      ⟨(Finset.inter_subset_left : t ∩ s ⊆ t), by rw [h2, h1]⟩
    refine Finset.mem_image.2 ⟨(v, u), Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact hu' ▸ Finset.mem_insert_self u _
    · have h3 : s.erase u = t ∩ s := by
        conv_lhs => rw [← hu']
        exact Finset.erase_insert hu
      rw [h3, hv']
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_univ, hs]

/-- The vertices `v` outside `s` for which `s` is the only face of `F` contained in `s ∪ {v}`. -/
def privateVertices (F : Finset (Finset α)) (s : Finset α) : Finset α :=
  sᶜ.filter fun v => ∀ t ∈ F, t ⊆ insert v s → t = s

theorem mem_privateVertices {F : Finset (Finset α)} {s : Finset α} {v : α} :
    v ∈ privateVertices F s ↔ v ∉ s ∧ ∀ t ∈ F, t ⊆ insert v s → t = s := by
  simp [privateVertices]

theorem card_privateVertices_le {F : Finset (Finset α)} {s : Finset α} (hs : #s = k) :
    #(privateVertices F s) ≤ Fintype.card α - k := by
  rw [← hs, ← Finset.card_compl]
  exact Finset.card_filter_le _ _

/-- The private vertices give distinct faces in the coboundary of `F`. -/
theorem sum_card_privateVertices_le {F : Finset (Finset α)} (hF : ∀ s ∈ F, #s = k) :
    ∑ s ∈ F, #(privateVertices F s) ≤ #(cobdSupport k F) := by
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun q => insert q.2 q.1) ?_ ?_
  · rintro ⟨s, v⟩ h
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 h)
    obtain ⟨h3, h4⟩ := mem_privateVertices.1 h2
    dsimp only at h1 h3 h4 ⊢
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
      ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem h3, hF s h1]⟩, ?_⟩)
    rw [cobdTwo_apply, Finset.sum_insert h3, Finset.erase_insert h3, Finset.sum_eq_zero, add_zero]
    · simp [indicatorTwo, h1]
    · intro u hu
      rw [indicatorTwo, ite_eq_right]
      intro h5
      have h6 := h4 _ h5 (Finset.erase_subset _ _)
      exact (h6 ▸ Finset.notMem_erase u (insert v s)) hu
  · rintro ⟨s, v⟩ h ⟨s', v'⟩ h' heq
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 h)
    obtain ⟨h1', h2'⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 h')
    dsimp only at h1 h2 h1' h2' heq
    obtain ⟨h3, h4⟩ := mem_privateVertices.1 h2
    have h5 : s' = s := h4 s' h1' (heq ▸ Finset.subset_insert _ _)
    subst h5
    have h6 : v ∈ insert v' s' := heq ▸ Finset.mem_insert_self v s'
    rcases Finset.mem_insert.1 h6 with rfl | h6
    · rfl
    · exact absurd h6 h3

/-- A vertex outside `s` that is not private gives a neighbour of `s` in `F`. -/
theorem card_le_privateVertices_add {F : Finset (Finset α)} (hF : ∀ s ∈ F, #s = k) {s : Finset α}
    (hs : s ∈ F) :
    Fintype.card α ≤ k + #(privateVertices F s) + #(F ∩ faceNbrs k s) := by
  have h1 : ∀ v : α, ∃ t, v ∉ s → v ∉ privateVertices F s →
      t ∈ F ∩ faceNbrs k s ∧ t \ s = {v} := by
    intro v
    by_cases hv : v ∉ s ∧ v ∉ privateVertices F s
    · obtain ⟨hv, hp⟩ := hv
      rw [mem_privateVertices] at hp
      push Not at hp
      obtain ⟨t, ht, hts, hne⟩ := hp hv
      have h2 : t \ s ⊆ {v} := fun u hu => by
        obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hu
        rcases Finset.mem_insert.1 (hts h3) with rfl | h5
        · exact Finset.mem_singleton_self u
        · exact absurd h5 h4
      have h3 : t \ s = {v} := by
        rcases Finset.subset_singleton_iff.1 h2 with h4 | h4
        · exact absurd (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.1 h4)
            (by rw [hF t ht, hF s hs])) hne
        · exact h4
      refine ⟨t, fun _ _ => ⟨Finset.mem_inter.2 ⟨ht, mem_faceNbrs.2 ⟨hF t ht, ?_⟩⟩, h3⟩⟩
      have h4 := Finset.card_sdiff_add_card_inter t s
      rw [h3, Finset.card_singleton, hF t ht] at h4
      omega
    · exact ⟨∅, fun h2 h3 => absurd ⟨h2, h3⟩ hv⟩
  choose g hg using h1
  have h2 : #(sᶜ \ privateVertices F s) ≤ #(F ∩ faceNbrs k s) := by
    refine Finset.card_le_card_of_injOn g (fun v hv => ?_) fun v hv w hw h => ?_
    · obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hv)
      exact Finset.mem_coe.2 (hg v (Finset.mem_compl.1 h3) h4).1
    · obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hv)
      obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hw)
      have h7 := (hg v (Finset.mem_compl.1 h3) h4).2
      rw [h, (hg w (Finset.mem_compl.1 h5) h6).2] at h7
      exact (Finset.singleton_injective h7).symm
  have h3 := Finset.le_card_sdiff (privateVertices F s) sᶜ
  have h4 := Finset.card_compl_add_card s
  rw [hF s hs] at h4
  omega

/-- **Small sets have large coboundaries**: `m n + m ≤ |δF| + m (k + m)` for `m = |F|`. -/
theorem card_mul_le_card_cobdSupport_add {F : Finset (Finset α)} (hF : ∀ s ∈ F, #s = k) :
    #F * (Fintype.card α + 1) ≤ #(cobdSupport k F) + #F * (k + #F) := by
  have h1 : ∀ s ∈ F, Fintype.card α + 1 ≤ #(privateVertices F s) + (k + #F) := fun s hs => by
    have h2 := card_le_privateVertices_add hF hs
    have h3 : #(F ∩ faceNbrs k s) < #F := by
      refine Finset.card_lt_card ⟨Finset.inter_subset_left, fun h => ?_⟩
      have h4 := (mem_faceNbrs.1 (Finset.mem_inter.1 (h hs)).2).2
      rw [Finset.inter_self, hF s hs] at h4
      omega
    omega
  have h2 := Finset.card_nsmul_le_sum F _ _ h1
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h2
  exact h2.trans (Nat.add_le_add_right (sum_card_privateVertices_le hF) _)

omit [Fintype α] in
/-- Averaging over all sequences of `t` elements of `F`. -/
theorem exists_sequence (F : Finset (Finset α)) (t : ℕ) (R : Finset α → Finset (Finset α))
    (hF : F.Nonempty) :
    ∃ g : Fin t → Finset α, (∀ i, g i ∈ F) ∧
      #(F.filter fun s => ∀ i, g i ∉ R s) * #F ^ t ≤ ∑ s ∈ F, (#F - #(F ∩ R s)) ^ t := by
  have h1 : ∑ g ∈ Fintype.piFinset fun _ : Fin t => F, #(F.filter fun s => ∀ i, g i ∉ R s) =
      ∑ s ∈ F, (#F - #(F ∩ R s)) ^ t := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.card_filter]
    have h2 : (Fintype.piFinset fun _ : Fin t => F).filter (fun g => ∀ i, g i ∉ R s) =
        Fintype.piFinset fun _ : Fin t => F \ R s := by
      ext g
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_sdiff]
      exact forall_and.symm
    rw [h2, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.card_sdiff_add_card_inter F (R s), Nat.add_sub_cancel]
  have hne : (Fintype.piFinset fun _ : Fin t => F).Nonempty :=
    Fintype.piFinset_nonempty.2 fun _ => hF
  obtain ⟨g, hg, hle⟩ := Finset.exists_le_of_sum_le (f := fun g : Fin t → Finset α =>
    #(F.filter fun s => ∀ i, g i ∉ R s) * #F ^ t)
    (g := fun _ => ∑ s ∈ F, (#F - #(F ∩ R s)) ^ t) hne (by
      rw [← Finset.sum_mul, h1, Finset.sum_const, Fintype.card_piFinset, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])
  exact ⟨g, fun i => Fintype.mem_piFinset.1 hg i, hle⟩

/-- **Partial domination** (compare Claim 3.2 of R. Meshulam and N. Wallach, arXiv:math/0609773).
Let `F` be a nonempty set of `m` faces with `k` vertices, `k < n`, let `ε > 0` and
`t ≥ m log(1/ε) / (n - k)`. Then there are `t` faces of `F` such that at most
`ε m + β / (n - k)` faces of `F` are not neighbours of one of them; here `β` is the total number of
private vertices. -/
theorem exists_dominating {F : Finset (Finset α)} (hF : ∀ s ∈ F, #s = k) (hne : F.Nonempty)
    (hk : k < Fintype.card α) {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (ht : #F * Real.log (1 / ε) ≤ t * (Fintype.card α - k)) :
    ∃ g : Fin t → Finset α, (∀ i, g i ∈ F) ∧
      (#(F \ univ.biUnion fun i => faceNbrs k (g i)) : ℝ) ≤
        ε * #F + (∑ s ∈ F, #(privateVertices F s) : ℕ) / (Fintype.card α - k) := by
  obtain ⟨g, hgF, hg⟩ := exists_sequence F t (faceNbrs k) hne
  refine ⟨g, hgF, ?_⟩
  have h1 : F \ univ.biUnion (fun i => faceNbrs k (g i)) =
      F.filter fun s => ∀ i, g i ∉ faceNbrs k s := by
    ext s
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      not_exists]
    refine and_congr_right fun hs => forall_congr' fun i => ?_
    rw [mem_faceNbrs_comm (hF _ (hgF i)) (hF s hs)]
  rw [h1]
  have hm : (0 : ℝ) < #F := by exact_mod_cast hne.card_pos
  have hD : (0 : ℝ) < Fintype.card α - k := by
    rw [sub_pos]; exact_mod_cast hk
  set D : ℝ := Fintype.card α - k with hDdef
  -- the bound for one face
  have key : ∀ s ∈ F, ((#F - #(F ∩ faceNbrs k s) : ℕ) : ℝ) ^ t ≤
      (ε + #(privateVertices F s) / D) * #F ^ t := by
    intro s hs
    have h2 := card_le_privateVertices_add hF hs
    have h3 : (#(privateVertices F s) : ℝ) ≤ D := by
      have := card_privateVertices_le (F := F) (hF s hs)
      rw [hDdef, le_sub_iff_add_le]
      exact_mod_cast (by omega : #(privateVertices F s) + k ≤ Fintype.card α)
    set q : ℝ := ((#(F ∩ faceNbrs k s) : ℕ) : ℝ)
    set β : ℝ := ((#(privateVertices F s) : ℕ) : ℝ)
    have h4 : D - β ≤ q := by
      have : (Fintype.card α : ℝ) ≤ k + β + q := by simp only [β, q]; exact_mod_cast h2
      rw [hDdef]; linarith
    have h5 : ((#F - #(F ∩ faceNbrs k s) : ℕ) : ℝ) = #F - q :=
      Nat.cast_sub (Finset.card_le_card Finset.inter_subset_left)
    have h6 : 0 ≤ #F - q := by rw [← h5]; positivity
    set a : ℝ := (D - β) / D
    have ha0 : 0 ≤ a := div_nonneg (by linarith) hD.le
    have ha1 : a ≤ 1 := by
      rw [div_le_one hD]
      have : 0 ≤ β := Nat.cast_nonneg _
      linarith
    have h7 : (#F - q) ≤ #F * Real.exp (-(D - β) / #F) := by
      have h8 := Real.add_one_le_exp (-(D - β) / #F)
      calc #F - q ≤ #F * (-(D - β) / #F + 1) := by field_simp; linarith
        _ ≤ _ := by gcongr
    calc ((#F - #(F ∩ faceNbrs k s) : ℕ) : ℝ) ^ t = (#F - q) ^ t := by rw [h5]
      _ ≤ (#F * Real.exp (-(D - β) / #F)) ^ t := pow_le_pow_left₀ h6 h7 t
      _ = Real.exp (t * (-(D - β) / #F)) * #F ^ t := by rw [mul_pow, ← Real.exp_nat_mul, mul_comm]
      _ ≤ Real.exp (a * Real.log ε) * #F ^ t := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
        rw [one_div, Real.log_inv] at ht
        have h9 : (t : ℝ) * (-(D - β) / #F) = -(a * (t * D / #F)) := by
          simp only [a]; field_simp
        have h10 : -Real.log ε ≤ t * D / #F := by
          rw [le_div_iff₀ hm]; linarith
        rw [h9]
        nlinarith
      _ = ε ^ a * 1 ^ (1 - a) * #F ^ t := by
        rw [Real.one_rpow, mul_one, Real.rpow_def_of_pos hε, mul_comm a]
      _ ≤ (a * ε + (1 - a) * 1) * #F ^ t := by
        gcongr
        exact Real.geom_mean_le_arith_mean2_weighted ha0 (by linarith) hε.le zero_le_one (by ring)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h11 : 1 - a = β / D := by simp only [a]; field_simp; ring
        rw [h11, mul_one]
        nlinarith
  have h2 : (#(F.filter fun s => ∀ i, g i ∉ faceNbrs k s) : ℝ) * #F ^ t ≤
      (ε * #F + (∑ s ∈ F, #(privateVertices F s) : ℕ) / D) * #F ^ t := by
    calc _ ≤ ∑ s ∈ F, ((#F - #(F ∩ faceNbrs k s) : ℕ) : ℝ) ^ t := by exact_mod_cast hg
      _ ≤ ∑ s ∈ F, (ε + #(privateVertices F s) / D) * #F ^ t := Finset.sum_le_sum key
      _ = _ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_div]
        push_cast
        ring
  exact le_of_mul_le_mul_right h2 (by positivity)

end TopComb.Expansion
