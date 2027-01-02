import SphericalRips.RipsLawInitGeom

/-!
# Regular simplex laws in `B'_N` and the splitting concentration at `ζ_n`

Manuscript, Section `sec:initial`, in the non-merging law spaces `B'_N`.

* `simplexIncl hN hα : Q_d → B'_N(b)` (`b` with `-cos b ≥ 1/d`, `N ≥ d + 1`): the uniform law on an
  inscribed regular simplex, one label per vertex (and labels of weight zero at a vertex). It is
  defined through the labelled simplices of the library (`LabelledSimplex.law` is a quotient map)
  and commutes with the level inclusions (`mono_comp_simplexIncl`) and the padding maps
  (`pad_comp_simplexIncl`) *strictly*.
* `critRec : B'_N(ζ_n) → Q_d`, the merged law (Lemma 2.3 of Lim–Mémoli–Wang: a balanced law of
  diameter at most `ζ_n` is the uniform law on a regular simplex), with
  `critRec ∘ simplexIncl = id` (`critRec_simplexIncl`).
* **Splitting concentration** (`concHomotopy`): since `B'_N` does not merge equal points, a law of
  `B'_N(ζ_n)` is a regular simplex whose vertex masses `1/(d+1)` may be split among several labels.
  The homotopy moves, at every vertex, the mass of the other labels linearly onto one label of
  maximal weight. Ties between maximal labels do not matter because the labels at a vertex are at
  the same point; continuity is proved on the finite closed cover by the choices of maximal labels
  (`LocallyFinite.continuous`), and the formula for the keys (`lawKey_conc`) shows that the
  homotopy is well defined on `B'_N`.
* `simplexHEquivCrit`: `simplexIncl : Q_d → B'_N(ζ_n)` is a homotopy equivalence with inverse
  `critRec` (this is Proposition `prop:initial` at `b = ζ_n`).
-/

noncomputable section

open Finset Topology Real
open scoped RealInnerProductSpace unitInterval
open TopComb TopComb.CriticalSphere TopComb.Discontinuity TopComb.Rips.Plateau

namespace SphericalRips.Law

variable {n N : ℕ}

/-! ## The uniform law on a labelled regular simplex -/

section Incl

/-- The weight `1/(d+1)` of a vertex of a regular simplex. -/
abbrev vw (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem vw_pos (n : ℕ) : 0 < vw n := by unfold vw; positivity

theorem card_fin_vert (n : ℕ) : Fintype.card (Fin (n + 2)) = n + 2 := Fintype.card_fin _

/-- The weighted tuple of a labelled regular simplex: labels `0, …, d` at the vertices with
weight `1/(d+1)`, further labels of weight zero at the vertex `0`. -/
def simplexTup (b : LabelledSimplex n (Fin (n + 2))) :
    (Fin N → Eu (n + 1)) × (Fin N → ℝ) :=
  (fun j => if h : j.1 < n + 2 then (b.vertex ⟨j.1, h⟩ : Eu (n + 1)) else (b.vertex 0 : Eu (n + 1)),
    fun j => if j.1 < n + 2 then vw n else 0)

theorem simplexTup_fst_castLE (hN : n + 2 ≤ N) (b : LabelledSimplex n (Fin (n + 2)))
    (i : Fin (n + 2)) : (simplexTup (N := N) b).1 (Fin.castLE hN i) = b.vertex i := by
  simp [simplexTup, i.2]

theorem simplexTup_snd_castLE (hN : n + 2 ≤ N) (b : LabelledSimplex n (Fin (n + 2)))
    (i : Fin (n + 2)) : (simplexTup (N := N) b).2 (Fin.castLE hN i) = vw n := by
  simp [simplexTup, i.2]

theorem exists_vertex_simplexTup (b : LabelledSimplex n (Fin (n + 2)))
    (j : Fin N) : ∃ i, (simplexTup (N := N) b).1 j = b.vertex i := by
  by_cases h : j.1 < n + 2
  · exact ⟨⟨j.1, h⟩, by simp [simplexTup, h]⟩
  · exact ⟨0, by simp [simplexTup, h]⟩

/-- Sums over the labels of `simplexTup` are sums over the vertices. -/
theorem sum_simplexTup (hN : n + 2 ≤ N) (b : LabelledSimplex n (Fin (n + 2))) {M : Type*}
    [AddCommMonoid M] (F : Eu (n + 1) × ℝ → M) (hF : ∀ x, F (x, 0) = 0) :
    ∑ j, F ((simplexTup (N := N) b).1 j, (simplexTup (N := N) b).2 j) =
      ∑ i : Fin (n + 2), F (b.vertex i, vw n) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hN)))]
  · rw [Finset.sum_image fun i _ i' _ h => Fin.castLE_injective hN h]
    exact Finset.sum_congr rfl fun i _ => by
      rw [simplexTup_fst_castLE, simplexTup_snd_castLE]
  · intro j _ hj
    have h : ¬ j.1 < n + 2 := by
      intro h
      exact hj (Finset.mem_image.mpr ⟨⟨j.1, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have e1 : (simplexTup (N := N) b).2 j = 0 := by simp [simplexTup, h]
    rw [e1]; exact hF _

theorem simplexTup_mem (hN : n + 2 ≤ N) {α : ℝ} (hα : 1 / ((n : ℝ) + 1) ≤ α)
    (b : LabelledSimplex n (Fin (n + 2))) :
    simplexTup b ∈ balLab (n + 1) N α fun _ => True := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hα
  refine ⟨⟨fun j => ?_, fun i j _ => ?_⟩, trivial, fun j => ?_, fun j hj => absurd
    (Finset.mem_univ j) hj, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := exists_vertex_simplexTup b j
    rw [hi]; exact AngSphere.coe_norm _
  · obtain ⟨k, hk⟩ := exists_vertex_simplexTup b i
    obtain ⟨l, hl⟩ := exists_vertex_simplexTup b j
    rw [hk, hl]
    by_cases hkl : k = l
    · subst hkl
      rw [real_inner_self_eq_norm_sq, AngSphere.coe_norm]; linarith
    · rw [b.inner_vertex hkl]
      have : -1 / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) := by ring
      rw [this]; linarith
  · simp only [simplexTup]; split_ifs
    · exact (vw_pos n).le
    · exact le_rfl
  · have h := sum_simplexTup hN b (fun a => a.2) fun _ => rfl
    simp only [Finset.sum_const, Finset.card_univ, card_fin_vert, nsmul_eq_mul] at h
    rw [h]; unfold vw; push_cast; field_simp
  · have h := sum_simplexTup hN b (fun a => a.2 • a.1) fun _ => zero_smul _ _
    simp only at h
    rw [h, ← Finset.smul_sum]
    have := b.sum_vertex (card_fin_vert n)
    rw [this, smul_zero]

theorem continuous_simplexTup :
    Continuous (simplexTup (n := n) (N := N)) := by
  refine Continuous.prodMk (continuous_pi fun j => ?_) continuous_const
  by_cases h : j.1 < n + 2
  · simp only [h, ↓reduceDIte]
    exact AngSphere.continuous_coe.comp (LabelledSimplex.continuous_vertex _)
  · simp only [h, ↓reduceDIte]
    exact AngSphere.continuous_coe.comp (LabelledSimplex.continuous_vertex _)

/-- The point of `E_N(α)` of a labelled regular simplex. -/
def simplexLab (hN : n + 2 ≤ N) {α : ℝ} (hα : 1 / ((n : ℝ) + 1) ≤ α) :
    C(LabelledSimplex n (Fin (n + 2)), BalLab (n + 1) N α fun _ => True) :=
  ⟨fun b => ⟨simplexTup b, simplexTup_mem hN hα b⟩,
    continuous_simplexTup.subtype_mk _⟩

/-- Keys of weighted tuples with possibly different numbers of labels are separated by the
functionals `∑ᵢ pᵢ f(xᵢ, pᵢ)`. -/
theorem lawKey_eq_of_lawFun_eq' {N' : ℕ} {z : (Fin N → Eu (n + 1)) × (Fin N → ℝ)}
    {z' : (Fin N' → Eu (n + 1)) × (Fin N' → ℝ)}
    (h : ∀ f : C(Eu (n + 1) × ℝ, ℝ),
      ∑ i, z.2 i * f (z.1 i, z.2 i) = ∑ i, z'.2 i * f (z'.1 i, z'.2 i)) :
    lawKey z = lawKey z' := by
  refine multiset_eq_of_sum_eq (fun a ha => ?_) (fun a ha => ?_) fun f => ?_
  · obtain ⟨i, rfl, hi⟩ := mem_lawKey.mp ha; exact hi
  · obtain ⟨i, rfl, hi⟩ := mem_lawKey.mp ha; exact hi
  · rw [← sum_eq_lawKey, ← sum_eq_lawKey]; exact h f

/-- The key of the law of a labelled regular simplex only depends on the simplex. -/
theorem lawKey_simplexTup_eq (hN : n + 2 ≤ N) {b b' : LabelledSimplex n (Fin (n + 2))}
    (h : LabelledSimplex.law (card_fin_vert n) b = LabelledSimplex.law (card_fin_vert n) b') :
    lawKey (simplexTup (N := N) b) = lawKey (simplexTup (N := N) b') := by
  obtain ⟨χ, hχ⟩ := LabelledSimplex.exists_perm_smul_eq (card_fin_vert n) h
  refine lawKey_eq_of_lawFun_eq fun f => ?_
  rw [sum_simplexTup hN b (fun a => a.2 * f a) fun _ => zero_mul _,
    sum_simplexTup hN b' (fun a => a.2 * f a) fun _ => zero_mul _]
  rw [← hχ]
  simp only [LabelledSimplex.vertex_smul, one_smul]
  exact Equiv.sum_comp (χ⁻¹ : Equiv.Perm (Fin (n + 2)))
    (fun i => vw n * f ((b'.vertex i : Eu (n + 1)), vw n))

theorem isQuotientMap_law (n : ℕ) :
    IsQuotientMap (LabelledSimplex.law (m := n) (card_fin_vert n)) :=
  IsQuotientMap.of_surjective_continuous (LabelledSimplex.law_surjective _)
    (LabelledSimplex.continuous_law _)

/-- The map `law` of labelled simplices as a continuous map. -/
def lawMap (n : ℕ) : C(LabelledSimplex n (Fin (n + 2)), SimplexSpace n) :=
  ⟨_, LabelledSimplex.continuous_law (card_fin_vert n)⟩

/-- **The inclusion `Q_d ↪ B'_N(b)`** of the uniform laws on inscribed regular simplices
(`-cos b ≥ 1/d`, `N ≥ d + 1`). -/
def simplexIncl (hN : n + 2 ≤ N) {α : ℝ} (hα : 1 / ((n : ℝ) + 1) ≤ α) :
    C(SimplexSpace n, BLaw (n + 1) N α fun _ => True) :=
  (isQuotientMap_law n).lift (f := lawMap n)
    ((⟨BLaw.mk, BLaw.continuous_mk⟩ : C(BalLab (n + 1) N α fun _ => True, _)).comp
      (simplexLab hN hα)) fun _ _ h => BLaw.mk_eq_mk_iff.mpr (lawKey_simplexTup_eq hN h)

theorem simplexIncl_law (hN : n + 2 ≤ N) {α : ℝ} (hα : 1 / ((n : ℝ) + 1) ≤ α)
    (b : LabelledSimplex n (Fin (n + 2))) :
    simplexIncl hN hα (LabelledSimplex.law (card_fin_vert n) b) =
      BLaw.mk (simplexLab hN hα b) :=
  DFunLike.congr_fun ((isQuotientMap_law n).lift_comp (f := lawMap n)
    ((⟨BLaw.mk, BLaw.continuous_mk⟩ : C(BalLab (n + 1) N α fun _ => True, _)).comp
      (simplexLab hN hα)) fun _ _ h => BLaw.mk_eq_mk_iff.mpr (lawKey_simplexTup_eq hN h)) b

/-- **Compatibility with the level inclusions** (strict). -/
theorem mono_comp_simplexIncl (hN : n + 2 ≤ N) {α α' : ℝ} (hα : 1 / ((n : ℝ) + 1) ≤ α)
    (h : α ≤ α') :
    (BLaw.mono h).comp (simplexIncl hN hα) = simplexIncl hN (hα.trans h) := by
  ext P
  obtain ⟨b, rfl⟩ := LabelledSimplex.law_surjective (card_fin_vert n) P
  simp only [ContinuousMap.comp_apply, simplexIncl_law, BLaw.mono_mk]
  rfl

/-- **Compatibility with the padding maps** `B'_N ↪ B'_{N+1}`. -/
theorem pad_comp_simplexIncl (hN : n + 2 ≤ N) {α : ℝ} (hα : 1 / ((n : ℝ) + 1) ≤ α)
    (hαb : BandParam (n + 1) α) :
    (BLaw.pad hαb).comp (simplexIncl hN hα) = simplexIncl (hN.trans (Nat.le_succ N)) hα := by
  ext P
  obtain ⟨b, rfl⟩ := LabelledSimplex.law_surjective (card_fin_vert n) P
  simp only [ContinuousMap.comp_apply, simplexIncl_law]
  change BLaw.mk (balLabPad hαb (simplexLab hN hα b)) = _
  refine BLaw.mk_eq_mk_iff.mpr ?_
  change lawKey (padTup (simplexTup (N := N) b)) = lawKey (simplexTup (N := N + 1) b)
  rw [lawKey_padTup]
  refine lawKey_eq_of_lawFun_eq' fun f => ?_
  rw [sum_simplexTup hN b (fun a => a.2 * f a) fun _ => zero_mul _,
    sum_simplexTup (hN.trans (Nat.le_succ N)) b (fun a => a.2 * f a) fun _ => zero_mul _]

end Incl

/-! ## The simplex scale -/

section Crit

/-- The level `-cos ζ_n = 1/d`. -/
theorem le_neg_cos_zeta (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ -cos (zeta n) := (neg_cos_zeta n).ge

/-- **The recovery at the simplex scale** `B'_N(ζ_n) → Q_d` (the merged law). -/
def critRec (n N : ℕ) : C(BLaw (n + 1) N (-cos (zeta n)) (fun _ => True), SimplexSpace n) :=
  BLaw.lift ⟨critLaw, continuous_critLaw⟩ fun _ _ h => critLaw_eq_of_lawKey_eq h

@[simp] theorem critRec_mk (z : BalLab (n + 1) N (-cos (zeta n)) fun _ => True) :
    critRec n N (BLaw.mk z) = critLaw z := rfl

open Classical in
theorem support_lawOf_simplexLab (hN : n + 2 ≤ N) {α : ℝ} (hα : 1 / ((n : ℝ) + 1) ≤ α)
    (b : LabelledSimplex n (Fin (n + 2))) :
    (lawOf (simplexLab hN hα b)).weights.support = Finset.univ.image b.vertex := by
  classical
  ext a
  rw [mem_support_lawOf, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, hx⟩
    have h : j.1 < n + 2 := by
      by_contra h
      exact hj (by simp [simplexLab, simplexTup, h])
    refine ⟨⟨j.1, h⟩, Finset.mem_univ _, Subtype.ext ?_⟩
    rw [← hx]; simp [simplexLab, simplexTup, h]
  · rintro ⟨i, -, rfl⟩
    refine ⟨Fin.castLE hN i, ?_, ?_⟩
    · change (simplexTup (N := N) b).2 (Fin.castLE hN i) ≠ 0
      rw [simplexTup_snd_castLE]; exact (vw_pos n).ne'
    · change (simplexTup (N := N) b).1 (Fin.castLE hN i) = _
      rw [simplexTup_fst_castLE]

open Classical in
theorem critLaw_simplexLab (hN : n + 2 ≤ N) (b : LabelledSimplex n (Fin (n + 2))) :
    critLaw (simplexLab hN (le_neg_cos_zeta n) b) = LabelledSimplex.law (card_fin_vert n) b := by
  classical
  refine RegularFrame.zeroMean_eq_of_support_eq ?_
  change (lawOf (simplexLab hN (le_neg_cos_zeta n) b)).weights.support = _
  rw [support_lawOf_simplexLab, LabelledSimplex.support_law]

/-- `critRec ∘ simplexIncl = id`. -/
theorem critRec_simplexIncl (hN : n + 2 ≤ N) (P : SimplexSpace n) :
    critRec n N (simplexIncl hN (le_neg_cos_zeta n) P) = P := by
  obtain ⟨b, rfl⟩ := LabelledSimplex.law_surjective (card_fin_vert n) P
  rw [simplexIncl_law, critRec_mk, critLaw_simplexLab]

end Crit

/-! ## Splitting concentration -/

section Conc

/-- The critical labeled space `E_N(ζ_n)`. -/
abbrev CritLab (n N : ℕ) := BalLab (n + 1) N (-cos (zeta n)) fun _ => True

/-- A choice of a label of maximal weight at every vertex: `χ j` is at the point of `j`, has
weight at least that of `j`, and depends only on the point of `j`. -/
def ConcValid (χ : Fin N → Fin N) (z : (Fin N → Eu (n + 1)) × (Fin N → ℝ)) : Prop :=
  ∀ j, z.1 (χ j) = z.1 j ∧ z.2 j ≤ z.2 (χ j) ∧ ∀ j', z.1 j' = z.1 j → χ j' = χ j

/-- The concentrated weights `(1 - s) p + s/(d+1) · [j is a chosen label]`. -/
def concW (n : ℕ) (χ : Fin N → Fin N) (s : ℝ) (p : Fin N → ℝ) : Fin N → ℝ :=
  fun j => (1 - s) * p j + if χ j = j then s * vw n else 0

variable {χ : Fin N → Fin N} {z : CritLab n N}

theorem ConcValid.rep (hχ : ConcValid χ z.1) (j : Fin N) : χ (χ j) = χ j :=
  (hχ j).2.2 (χ j) (hχ j).1

/-- The vertex of the critical law at a label. -/
theorem weight_le_vw (z : CritLab n N) (j : Fin N) : z.1.2 j ≤ vw n := by
  classical
  obtain ⟨v, hv, hvj⟩ := exists_vertex_eq_crit z j
  have h : _ = vw n := sum_weight_vertex_crit z hv
  rw [← h]
  have := Finset.single_le_sum (f := fun i => z.1.2 i *
    (if z.1.1 i = (v : Eu (n + 1)) then 1 else 0)) (fun i _ => by
      split_ifs <;> simp [z.2.2.2.1 i]) (Finset.mem_univ j)
  simpa [hvj] using this

theorem rep_weight_pos (hχ : ConcValid χ z.1) (j : Fin N) : 0 < z.1.2 (χ j) := by
  classical
  obtain ⟨v, hv, hvj⟩ := exists_vertex_eq_crit z j
  have h := sum_weight_vertex_crit z hv
  by_contra hle
  push Not at hle
  have : ∑ i, z.1.2 i * (if z.1.1 i = (v : Eu (n + 1)) then 1 else 0) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : z.1.1 i = (v : Eu (n + 1))
    · simp only [hi, ↓reduceIte, mul_one]
      have hij : z.1.1 i = z.1.1 j := hi.trans hvj
      have h1 := (hχ i).2.1
      rw [(hχ j).2.2 i hij] at h1
      linarith
    · simp [hi]
  linarith [vw_pos n]

/-- The chosen labels: a Finset. -/
def reps (χ : Fin N → Fin N) : Finset (Fin N) := Finset.univ.filter fun j => χ j = j

theorem mem_reps {j : Fin N} : j ∈ reps χ ↔ χ j = j := by simp [reps]

theorem injOn_reps (hχ : ConcValid χ z.1) : Set.InjOn z.1.1 (reps χ) := by
  intro j hj j' hj' h
  rw [Finset.mem_coe, mem_reps] at hj hj'
  have := (hχ j).2.2 j' h.symm
  rw [hj, hj'] at this
  exact this.symm

/-- The points of the chosen labels are the vertices of the critical law. -/
theorem image_reps (hχ : ConcValid χ z.1) :
    (reps χ).image z.1.1 =
      (critLaw z).1.1.weights.support.image
        (fun a : AngSphere (SphereAmbient n) => (a : Eu (n + 1))) := by
  classical
  ext v
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j, -, rfl⟩
    obtain ⟨a, ha, hav⟩ := exists_vertex_eq_crit z j
    exact ⟨a, ha, hav⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi⟩ := exists_label_of_mem_support ha
    exact ⟨χ i, mem_reps.mpr (hχ.rep i), ((hχ i).1).trans hi⟩

theorem sum_reps (hχ : ConcValid χ z.1) {M : Type*} [AddCommMonoid M] (g : Eu (n + 1) → M) :
    ∑ j ∈ reps χ, g (z.1.1 j) =
      ∑ a ∈ (critLaw z).1.1.weights.support, g (a : Eu (n + 1)) := by
  classical
  rw [← Finset.sum_image (injOn_reps hχ), image_reps hχ]
  exact Finset.sum_image fun a _ a' _ h => Subtype.ext h

theorem card_reps (hχ : ConcValid χ z.1) : ((reps χ).card : ℝ) = (n : ℝ) + 2 := by
  have h := sum_reps hχ (M := ℝ) fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h, (isRegularSphereSimplex_support (critLaw z)).1, finrank_sphereAmbient]
  push_cast; ring

theorem concW_mem (hχ : ConcValid χ z.1) (s : I) :
    (z.1.1, concW n χ s z.1.2) ∈ balLab (n + 1) N (-cos (zeta n)) fun _ => True := by
  classical
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  refine ⟨z.2.1, trivial, fun j => ?_, fun j hj => absurd (Finset.mem_univ j) hj, ?_, ?_⟩
  · simp only [concW]
    have := z.2.2.2.1 j
    have h1 : 0 ≤ 1 - (s : ℝ) := by linarith
    have h2 : 0 ≤ (s : ℝ) * vw n := mul_nonneg hs0 (vw_pos n).le
    split_ifs <;> positivity
  · have h1 : ∑ j, z.1.2 j = 1 := by simpa using z.2.2.2.2.2.1
    have e : ∀ j, concW n χ s z.1.2 j =
        (1 - (s : ℝ)) * z.1.2 j + (if χ j = j then (s : ℝ) * vw n else 0) := fun j => rfl
    change ∑ j ∈ Finset.univ, concW n χ s z.1.2 j = 1
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, ← Finset.mul_sum, h1,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (1 - (s : ℝ)) * 1 + ((reps χ).card : ℝ) * ((s : ℝ) * vw n) = 1
    rw [card_reps hχ]; unfold vw; field_simp; ring
  · have h1 : ∑ j, z.1.2 j • z.1.1 j = 0 := by simpa using z.2.2.2.2.2.2
    have e : ∀ j, concW n χ s z.1.2 j • z.1.1 j =
        (1 - (s : ℝ)) • (z.1.2 j • z.1.1 j) +
          (if χ j = j then ((s : ℝ) * vw n) • z.1.1 j else 0) := by
      intro j; simp only [concW, add_smul, mul_smul]; split_ifs <;> simp [mul_smul]
    change ∑ j ∈ Finset.univ, concW n χ s z.1.2 j • z.1.1 j = 0
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, ← Finset.smul_sum, h1,
      smul_zero, zero_add, ← Finset.sum_filter, ← Finset.smul_sum]
    change ((s : ℝ) * vw n) • ∑ j ∈ reps χ, (fun x => x) (z.1.1 j) = 0
    rw [sum_reps hχ (fun x => x),
      sum_eq_zero_of_isRegularSphereSimplex (finrank_pos_sphereAmbient n)
        (isRegularSphereSimplex_support (critLaw z)), smul_zero]

/-- The (point, weight) pairs of the key that have maximal weight at their point. -/
def maxKey (K : Multiset (Eu (n + 1) × ℝ)) : Finset (Eu (n + 1) × ℝ) := by
  classical
  exact K.toFinset.filter fun a => ∀ b ∈ K, b.1 = a.1 → b.2 ≤ a.2

theorem image_reps_pairs (hχ : ConcValid χ z.1) :
    (reps χ).image (fun j => (z.1.1 j, z.1.2 j)) = maxKey (lawKey z.1) := by
  classical
  ext a
  simp only [Finset.mem_image, maxKey, Finset.mem_filter, Multiset.mem_toFinset]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [mem_reps] at hj
    have hpos := rep_weight_pos hχ j
    rw [hj] at hpos
    refine ⟨mem_lawKey.mpr ⟨j, rfl, hpos.ne'⟩, fun b hb hb1 => ?_⟩
    obtain ⟨i, rfl, -⟩ := mem_lawKey.mp hb
    have := (hχ i).2.1
    rw [(hχ j).2.2 i hb1, hj] at this
    exact this
  · rintro ⟨ha, hmax⟩
    obtain ⟨i, rfl, hi⟩ := mem_lawKey.mp ha
    refine ⟨χ i, mem_reps.mpr (hχ.rep i), ?_⟩
    have hle := (hχ i).2.1
    have hpi : 0 < z.1.2 i := lt_of_le_of_ne (z.2.2.2.1 i) (Ne.symm hi)
    have hmem : (z.1.1 (χ i), z.1.2 (χ i)) ∈ lawKey z.1 :=
      mem_lawKey.mpr ⟨χ i, rfl, (lt_of_lt_of_le hpi hle).ne'⟩
    have hge := hmax _ hmem (hχ i).1
    exact Prod.ext (hχ i).1 (le_antisymm (by simpa using hge) hle)

theorem sum_reps_pairs (hχ : ConcValid χ z.1) {M : Type*} [AddCommMonoid M]
    (H : Eu (n + 1) × ℝ → M) :
    ∑ j ∈ reps χ, H (z.1.1 j, z.1.2 j) = ∑ a ∈ maxKey (lawKey z.1), H a := by
  classical
  rw [← image_reps_pairs hχ, Finset.sum_image]
  intro j hj j' hj' h
  exact injOn_reps hχ hj hj' (congrArg Prod.fst h)

/-- **The keys of the concentration** depend only on the key. -/
theorem lawKey_conc {z z' : CritLab n N} (hzz : lawKey z.1 = lawKey z'.1) {χ ψ : Fin N → Fin N}
    (hχ : ConcValid χ z.1) (hψ : ConcValid ψ z'.1) (s : ℝ) :
    lawKey (z.1.1, concW n χ s z.1.2) = lawKey (z'.1.1, concW n ψ s z'.1.2) := by
  classical
  refine lawKey_eq_of_lawFun_eq fun f => ?_
  let G : Eu (n + 1) × ℝ → ℝ := fun a => (1 - s) * a.2 * f (a.1, (1 - s) * a.2)
  let H : Eu (n + 1) × ℝ → ℝ := fun a => ((1 - s) * a.2 + s * vw n) *
    f (a.1, (1 - s) * a.2 + s * vw n) - G a
  have hdec : ∀ (w : CritLab n N) (ρ : Fin N → Fin N),
      ∑ i, concW n ρ s w.1.2 i * f (w.1.1 i, concW n ρ s w.1.2 i) =
        ∑ i, G (w.1.1 i, w.1.2 i) + ∑ i ∈ reps ρ, H (w.1.1 i, w.1.2 i) := by
    intro w ρ
    rw [reps, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [concW, G, H]
    split_ifs <;> simp
  rw [hdec z χ, hdec z' ψ, sum_reps_pairs hχ, sum_reps_pairs hψ, hzz]
  congr 1
  exact sum_eq_of_lawKey_eq hzz G fun x => by simp [G]

theorem concW_zero (χ : Fin N → Fin N) (p : Fin N → ℝ) : concW n χ 0 p = p := by
  funext j; simp [concW]

/-- Every point of `E_N(ζ_n)` has a choice of maximal labels. -/
theorem exists_concValid (z : CritLab n N) : ∃ χ, ConcValid χ z.1 := by
  classical
  let S : Fin N → Finset (Fin N) := fun j => Finset.univ.filter fun i => z.1.1 i = z.1.1 j
  have hS : ∀ j, (S j).Nonempty := fun j => ⟨j, by simp [S]⟩
  let pick : Finset (Fin N) → Fin N → Fin N := fun T d =>
    if h : T.Nonempty then (T.exists_max_image z.1.2 h).choose else d
  have hpick : ∀ j, pick (S j) j ∈ S j ∧ ∀ i ∈ S j, z.1.2 i ≤ z.1.2 (pick (S j) j) := by
    intro j
    simp only [pick, hS j, ↓reduceDIte]
    exact (S j).exists_max_image z.1.2 (hS j) |>.choose_spec
  refine ⟨fun j => pick (S j) j, fun j => ⟨?_, ?_, fun j' hj' => ?_⟩⟩
  · have := (hpick j).1
    simpa [S] using this
  · exact (hpick j).2 j (by simp [S])
  · have hS' : S j' = S j := by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hj']
    simp only [hS', pick, hS j, ↓reduceDIte]

/-- The closed sets of the cover: `χ` is a valid choice. -/
def concSet (n : ℕ) (χ : Fin N → Fin N) : Set (I × CritLab n N) := {q | ConcValid χ q.2.1}

theorem isClosed_concSet (χ : Fin N → Fin N) : IsClosed (concSet n χ) := by
  classical
  have hx : ∀ j, Continuous fun q : I × CritLab n N => q.2.1.1 j :=
    fun j => (continuous_apply j).comp (continuous_fst.comp (continuous_subtype_val.comp
      continuous_snd))
  have hp : ∀ j, Continuous fun q : I × CritLab n N => q.2.1.2 j :=
    fun j => (continuous_apply j).comp (continuous_snd.comp (continuous_subtype_val.comp
      continuous_snd))
  have e : concSet n χ = ⋂ j, ({q : I × CritLab n N | q.2.1.1 (χ j) = q.2.1.1 j} ∩
      {q | q.2.1.2 j ≤ q.2.1.2 (χ j)} ∩
      ⋂ j', {q : I × CritLab n N | q.2.1.1 j' = q.2.1.1 j → χ j' = χ j}) := by
    ext q; simp [concSet, ConcValid, and_assoc]
  rw [e]
  refine isClosed_iInter fun j => ((isClosed_eq (hx _) (hx _)).inter
    (isClosed_le (hp _) (hp _))).inter (isClosed_iInter fun j' => ?_)
  by_cases h : χ j' = χ j
  · simp only [h, imp_true_iff, Set.ofPred_true]; exact isClosed_univ
  · have e2 : {q : I × CritLab n N | q.2.1.1 j' = q.2.1.1 j → χ j' = χ j} =
        {q | ⟪q.2.1.1 j', q.2.1.1 j⟫ ≤ 0} := by
      ext q
      simp only [h, imp_false, Set.mem_ofPred_eq]
      rw [label_eq_iff_crit q.2 j' j, not_lt]
    rw [e2]
    exact isClosed_le ((hx j').inner (hx j)) continuous_const

/-- The concentration on a valid piece, as a point of `E_N(ζ_n)`. -/
def concPt (χ : Fin N → Fin N) (q : concSet n χ) : CritLab n N :=
  ⟨(q.1.2.1.1, concW n χ q.1.1 q.1.2.1.2), concW_mem q.2 q.1.1⟩

theorem continuous_concPt (χ : Fin N → Fin N) : Continuous (concPt (n := n) χ) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp
      continuous_subtype_val))
  · refine continuous_pi fun j => ?_
    simp only [concW]
    have hs : Continuous fun q : concSet n χ => (q.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hp : Continuous fun q : concSet n χ => q.1.2.1.2 j :=
      (continuous_apply j).comp (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val)))
    split_ifs
    · exact ((continuous_const.sub hs).mul hp).add (hs.mul continuous_const)
    · exact ((continuous_const.sub hs).mul hp).add continuous_const

/-- The concentration on `[0, 1] × E_N(ζ_n)`, with a chosen valid choice. -/
def concFun (q : I × CritLab n N) : BLaw (n + 1) N (-cos (zeta n)) fun _ => True :=
  BLaw.mk (concPt (exists_concValid q.2).choose ⟨q, (exists_concValid q.2).choose_spec⟩)

theorem concFun_eq (χ : Fin N → Fin N) (q : concSet n χ) :
    concFun q.1 = BLaw.mk (concPt χ q) :=
  BLaw.mk_eq_mk_iff.mpr (lawKey_conc rfl (exists_concValid q.1.2).choose_spec q.2 _)

theorem continuous_concFun : Continuous (concFun (n := n) (N := N)) := by
  refine LocallyFinite.continuous (f := fun χ : Fin N → Fin N => concSet n χ)
    (locallyFinite_of_finite _) ?_ (fun χ => isClosed_concSet χ) fun χ => ?_
  · refine Set.eq_univ_of_forall fun q => Set.mem_iUnion.mpr ?_
    exact ⟨_, (exists_concValid q.2).choose_spec⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (concSet n χ).domRestrict concFun = fun q => BLaw.mk (concPt χ q) :=
      funext fun q => concFun_eq χ q
    rw [this]
    exact BLaw.continuous_mk.comp (continuous_concPt χ)

theorem concFun_eq_of_lawKey_eq (s : I) {z z' : CritLab n N} (h : lawKey z.1 = lawKey z'.1) :
    concFun (s, z) = concFun (s, z') :=
  BLaw.mk_eq_mk_iff.mpr (lawKey_conc h (exists_concValid z).choose_spec
    (exists_concValid z').choose_spec _)

/-- The concentration on `[0, 1] × B'_N(ζ_n)`. -/
def concLaw (q : I × BLaw (n + 1) N (-cos (zeta n)) fun _ => True) :
    BLaw (n + 1) N (-cos (zeta n)) fun _ => True :=
  Quotient.liftOn q.2 (fun z => concFun (q.1, z)) fun _ _ h => concFun_eq_of_lawKey_eq q.1 h

theorem continuous_concLaw : Continuous (concLaw (n := n) (N := N)) :=
  BLaw.isQuotientMap_mk.continuous_lift_prod_right (continuous_concFun (n := n) (N := N))

theorem concLaw_zero (q : BLaw (n + 1) N (-cos (zeta n)) fun _ => True) : concLaw (0, q) = q := by
  induction q using BLaw.ind with
  | h z =>
  change concFun (0, z) = BLaw.mk z
  obtain ⟨χ, hχ⟩ := exists_concValid z
  rw [concFun_eq χ ⟨(0, z), hχ⟩]
  congr 1
  apply Subtype.ext
  change (z.1.1, concW n χ 0 z.1.2) = z.1
  rw [concW_zero]

theorem concLaw_one (hN : n + 2 ≤ N) (q : BLaw (n + 1) N (-cos (zeta n)) fun _ => True) :
    concLaw (1, q) = simplexIncl hN (le_neg_cos_zeta n) (critRec n N q) := by
  classical
  induction q using BLaw.ind with
  | h z =>
  change concFun (1, z) = _
  obtain ⟨χ, hχ⟩ := exists_concValid z
  rw [concFun_eq χ ⟨(1, z), hχ⟩, critRec_mk]
  obtain ⟨b, hb⟩ := LabelledSimplex.law_surjective (card_fin_vert n) (critLaw z)
  rw [← hb, simplexIncl_law]
  refine BLaw.mk_eq_mk_iff.mpr (lawKey_eq_of_lawFun_eq fun f => ?_)
  change ∑ i, concW n χ 1 z.1.2 i * f (z.1.1 i, concW n χ 1 z.1.2 i) =
    ∑ i, (simplexTup (N := N) b).2 i * f ((simplexTup (N := N) b).1 i, (simplexTup (N := N) b).2 i)
  rw [sum_simplexTup hN b (fun a => a.2 * f a) fun _ => zero_mul _]
  have h1 : ∀ i, concW n χ 1 z.1.2 i * f (z.1.1 i, concW n χ 1 z.1.2 i) =
      if χ i = i then vw n * f (z.1.1 i, vw n) else 0 := by
    intro i; simp only [concW]; split_ifs <;> simp
  simp only [h1]
  rw [← Finset.sum_filter]
  change ∑ i ∈ reps χ, (fun x => vw n * f (x, vw n)) (z.1.1 i) = _
  rw [sum_reps hχ (fun x => vw n * f (x, vw n)), hb.symm, LabelledSimplex.support_law,
    Finset.sum_image fun i _ i' _ h => b.vertex_injective h]

/-- **The splitting concentration** `id ≃ simplexIncl ∘ critRec` on `B'_N(ζ_n)`. -/
def concHomotopy (hN : n + 2 ≤ N) :
    ContinuousMap.Homotopy (ContinuousMap.id (BLaw (n + 1) N (-cos (zeta n)) fun _ => True))
      ((simplexIncl hN (le_neg_cos_zeta n)).comp (critRec n N)) where
  toFun := concLaw
  continuous_toFun := continuous_concLaw
  map_zero_left q := concLaw_zero q
  map_one_left q := concLaw_one hN q

/-- **Proposition `prop:initial` at `b = ζ_n`**: `Q_d ↪ B'_N(ζ_n)` is a homotopy equivalence,
with homotopy inverse the merged law `critRec`. -/
def simplexHEquivCrit (hN : n + 2 ≤ N) :
    ContinuousMap.HomotopyEquiv (SimplexSpace n)
      (BLaw (n + 1) N (-cos (zeta n)) fun _ => True) where
  toFun := simplexIncl hN (le_neg_cos_zeta n)
  invFun := critRec n N
  left_inv := by
    have : (critRec n N).comp (simplexIncl hN (le_neg_cos_zeta n)) = ContinuousMap.id _ :=
      ContinuousMap.ext fun P => critRec_simplexIncl hN P
    rw [this]
  right_inv := ⟨(concHomotopy hN).symm⟩

theorem simplexHEquivCrit_toFun (hN : n + 2 ≤ N) :
    (simplexHEquivCrit hN).toFun = simplexIncl hN (le_neg_cos_zeta n) := rfl

end Conc

end SphericalRips.Law
