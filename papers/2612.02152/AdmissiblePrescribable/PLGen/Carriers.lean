module

public import AdmissiblePrescribable.PLGen.Pieces

@[expose] public section

/-!
# Heads and tails of carriers

For a set `A` of fixed points and a predicate `P` of free vertices (`P v ↔ v ∈ V ∧ v ∉ A` on the
vertex set `V`), a carrier `t ⊆ V` splits into its head `t ∩ A` and its tail `t.subtype P`.

* `sum_head_tail`, `image_head_tail`: sums and images split.
* `disjoint_openCone_heads`: hypothesis (Disj) of `RelCore/Deduction.lean`, from injectivity of `h`
  on the hull of two heads (supplied by `shared_tail`).
* `eq_of_mem_openS_of_indep`: a map affine on a simplex with independent lifted vertex values is
  injective on the open simplex.
-/

noncomputable section

open Set Finset Module Geometry

namespace AdmissiblePrescribable.PLGen

open PLApprox (liftw)

variable {M d : ℕ}

local notation "𝔼" => Fin M → ℝ

/-- The free-vertex predicate. -/
def FreeP (A : Set 𝔼) (V : Finset 𝔼) (v : 𝔼) : Prop := v ∈ V ∧ v ∉ A

instance (A : Set 𝔼) [DecidablePred (· ∈ A)] (V : Finset 𝔼) : DecidablePred (FreeP A V) :=
  fun v => inferInstanceAs (Decidable (v ∈ V ∧ v ∉ A))

instance (A : Set (Fin M → ℝ)) [DecidablePred (· ∈ A)] (V : Finset (Fin M → ℝ)) :
    Fintype (Subtype (FreeP A V)) :=
  Fintype.subtype (V.filter (· ∉ A)) fun v => by simp [FreeP]

section Split

variable (A : Set (Fin M → ℝ)) [DecidablePred (· ∈ A)] (V : Finset (Fin M → ℝ))

theorem filter_notMem_eq_map {t : Finset 𝔼} (htV : t ⊆ V) :
    t.filter (· ∉ A) = (t.subtype (FreeP A V)).map (Function.Embedding.subtype _) := by
  rw [Finset.subtype_map]
  exact Finset.filter_congr fun v hv => ⟨fun h => ⟨htV hv, h⟩, fun h => h.2⟩

theorem sum_head_tail {N : Type*} [AddCommMonoid N] {t : Finset 𝔼} (htV : t ⊆ V) (f : 𝔼 → N) :
    ∑ v ∈ t, f v = ∑ v ∈ t.filter (· ∈ A), f v + ∑ u ∈ t.subtype (FreeP A V), f u := by
  rw [← sum_filter_add_sum_filter_not t (· ∈ A), filter_notMem_eq_map A V htV, sum_map]
  rfl

theorem image_head_tail {N : Type*} {t : Finset 𝔼} (htV : t ⊆ V) (f : 𝔼 → N) :
    f '' (t : Set 𝔼) = f '' ((t.filter (· ∈ A) : Finset 𝔼) : Set 𝔼) ∪
      (fun u : Subtype (FreeP A V) => f u) '' ((t.subtype (FreeP A V) : Finset _) : Set _) := by
  have h1 : ((fun u : Subtype (FreeP A V) => f u) '' ((t.subtype (FreeP A V) : Finset _) : Set _))
      = f '' ((t.filter (· ∉ A) : Finset 𝔼) : Set 𝔼) := by
    rw [filter_notMem_eq_map A V htV, coe_map, ← Set.image_comp]
    rfl
  rw [h1, ← Set.image_union, ← coe_union, filter_union_filter_not_eq]

theorem card_head_tail {t : Finset 𝔼} (htV : t ⊆ V) :
    #(t.filter (· ∈ A)) + #(t.subtype (FreeP A V)) = #t := by
  have := sum_head_tail A V htV (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at this
  exact this.symm

theorem eq_of_head_tail {t t' : Finset 𝔼} (htV : t ⊆ V) (ht'V : t' ⊆ V)
    (hH : t.filter (· ∈ A) = t'.filter (· ∈ A))
    (hG : t.subtype (FreeP A V) = t'.subtype (FreeP A V)) : t = t' := by
  rw [← filter_union_filter_not_eq (p := (· ∈ A)) t, ← filter_union_filter_not_eq (p := (· ∈ A)) t',
    hH, filter_notMem_eq_map A V htV, filter_notMem_eq_map A V ht'V, hG]

end Split

/-- **(Disj).** Distinct heads whose union `h` maps injectively have disjoint open cones. -/
theorem disjoint_openCone_heads {K : SimplicialComplex ℝ 𝔼} {h : 𝔼 → Fin d → ℝ}
    {H H' : Finset 𝔼} (hH : H.Nonempty → H ∈ K.faces) (hH' : H'.Nonempty → H' ∈ K.faces)
    (Aff Aff' : 𝔼 →ᵃ[ℝ] (Fin d → ℝ)) (hAff : EqOn h Aff (convexHull ℝ (H : Set 𝔼)))
    (hAff' : EqOn h Aff' (convexHull ℝ (H' : Set 𝔼)))
    (hinj : InjOn h (convexHull ℝ ((H ∪ H' : Finset 𝔼) : Set 𝔼))) (hne : H ≠ H') :
    Disjoint (RelCore.openCone (fun v => liftw (h v) 1) H)
      (RelCore.openCone (fun v => liftw (h v) 1) H') := by
  classical
  rw [Set.disjoint_left]
  rintro w ⟨a, ha, rfl⟩ ⟨a', ha', hw⟩
  have hl : ∀ (G : Finset 𝔼) (c : 𝔼 → ℝ),
      ∑ v ∈ G, c v • liftw (h v) 1 = liftw (∑ v ∈ G, c v • h v) (∑ v ∈ G, c v) :=
    fun G c => liftw_sum G c h
  rw [hl, hl] at hw
  obtain ⟨hw1, hw2⟩ := liftw_injective hw
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · rcases H'.eq_empty_or_nonempty with rfl | hH'ne
    · exact hne rfl
    · simp only [sum_empty] at hw2
      exact (Finset.sum_pos (fun v hv => ha' v hv) hH'ne).ne' hw2.symm
  rcases H'.eq_empty_or_nonempty with rfl | hH'ne
  · simp only [sum_empty] at hw2
    exact (Finset.sum_pos (fun v hv => ha v hv) hHne).ne' hw2
  set s := ∑ v ∈ H, a v with hs
  have hspos : 0 < s := Finset.sum_pos (fun v hv => ha v hv) hHne
  have hq : ∀ (G : Finset 𝔼) (c : 𝔼 → ℝ) (A' : 𝔼 →ᵃ[ℝ] (Fin d → ℝ)),
      G ∈ K.faces → EqOn h A' (convexHull ℝ (G : Set 𝔼)) → (∀ v ∈ G, 0 < c v) →
      ∑ v ∈ G, c v = s →
      ∑ v ∈ G, (c v / s) • v ∈ openS G ∧ h (∑ v ∈ G, (c v / s) • v) = s⁻¹ • ∑ v ∈ G, c v • h v := by
    intro G c A' hG hA' hc hcs
    have h1 : ∑ v ∈ G, c v / s = 1 := by rw [← Finset.sum_div, hcs, div_self hspos.ne']
    have hmem : ∑ v ∈ G, (c v / s) • v ∈ openS G :=
      (mem_openS_iff (K.indep hG)).2 ⟨fun v => c v / s, fun v hv => div_pos (hc v hv) hspos,
        h1, rfl⟩
    refine ⟨hmem, ?_⟩
    rw [hA' (intrinsicInterior_subset hmem), affine_sum A' G _ _ h1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun v hv => by
      rw [← hA' (subset_convexHull ℝ _ hv), smul_smul, div_eq_inv_mul]
  obtain ⟨hqH, hhq⟩ := hq H a Aff (hH hHne) hAff ha rfl
  obtain ⟨hqH', hhq'⟩ := hq H' a' Aff' (hH' hH'ne) hAff' ha' hw2.symm
  have hsub : ∀ G ⊆ H ∪ H', convexHull ℝ (G : Set 𝔼) ⊆ convexHull ℝ ((H ∪ H' : Finset 𝔼) : Set 𝔼) :=
    fun G hG => convexHull_mono (coe_subset.2 hG)
  have heq := hinj (hsub H subset_union_left (intrinsicInterior_subset hqH))
    (hsub H' subset_union_right (intrinsicInterior_subset hqH')) (by rw [hhq, hhq', hw1])
  rw [heq] at hqH
  exact hne (SimplicialComplex.eq_of_mem_intrinsicInterior (hH hHne) (hH' hH'ne) hqH hqH')

/-- The lifted value at a convex combination of vertices. -/
theorem liftw_eq_sum {t : Finset 𝔼} {g : 𝔼 → Fin d → ℝ} (Aff : 𝔼 →ᵃ[ℝ] (Fin d → ℝ))
    (hAff : EqOn g Aff (convexHull ℝ (t : Set 𝔼))) (c : 𝔼 → ℝ) (hc0 : ∀ v ∈ t, 0 ≤ c v)
    (hc : ∑ v ∈ t, c v = 1) :
    liftw (g (∑ v ∈ t, c v • v)) 1 = ∑ v ∈ t, c v • liftw (g v) 1 := by
  have hm : ∑ v ∈ t, c v • v ∈ convexHull ℝ (t : Set 𝔼) :=
    (convex_convexHull ℝ _).sum_mem hc0 hc fun v hv => subset_convexHull ℝ _ hv
  rw [liftw_sum, hc, hAff hm, affine_sum Aff t c _ hc]
  congr 1
  exact Finset.sum_congr rfl fun v hv => by rw [hAff (subset_convexHull ℝ _ hv)]

/-- A map affine on a simplex with independent lifted vertex values is injective on its open
simplex. -/
theorem eq_of_mem_openS_of_indep {K : SimplicialComplex ℝ 𝔼} {t : Finset 𝔼} (ht : t ∈ K.faces)
    {g : 𝔼 → Fin d → ℝ} (Aff : 𝔼 →ᵃ[ℝ] (Fin d → ℝ)) (hAff : EqOn g Aff (convexHull ℝ (t : Set 𝔼)))
    (hli : LinearIndependent ℝ fun v : ↥t => liftw (g v) 1) {z z' : 𝔼} (hz : z ∈ openS t)
    (hz' : z' ∈ openS t) (hg : g z = g z') : z = z' := by
  classical
  obtain ⟨w, hw0, hw1, rfl⟩ := (mem_openS_iff (K.indep ht)).1 hz
  obtain ⟨w', hw0', hw1', rfl⟩ := (mem_openS_iff (K.indep ht)).1 hz'
  have hval : ∀ c : 𝔼 → ℝ, (∀ v ∈ t, 0 < c v) → ∑ v ∈ t, c v = 1 →
      ∑ v ∈ t, c v • liftw (g v) 1 = liftw (g (∑ v ∈ t, c v • v)) 1 := by
    intro c hc0 hc
    have hm : ∑ v ∈ t, c v • v ∈ convexHull ℝ (t : Set 𝔼) :=
      (convex_convexHull ℝ _).sum_mem (fun v hv => (hc0 v hv).le) hc
        fun v hv => subset_convexHull ℝ _ hv
    rw [liftw_sum, hc, hAff hm, affine_sum Aff t c _ hc]
    congr 1
    exact Finset.sum_congr rfl fun v hv => by rw [hAff (subset_convexHull ℝ _ hv)]
  have hdiff : ∑ v : ↥t, (w v - w' v) • liftw (g v) 1 = 0 := by
    rw [Finset.sum_coe_sort t fun v => (w v - w' v) • liftw (g v) 1]
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [hval w hw0 hw1, hval w' hw0' hw1', hg, sub_self]
  have h0 := Fintype.linearIndependent_iff.1 hli (fun v => w v - w' v) hdiff
  exact Finset.sum_congr rfl fun v hv => by rw [sub_eq_zero.1 (h0 ⟨v, hv⟩)]

end AdmissiblePrescribable.PLGen
