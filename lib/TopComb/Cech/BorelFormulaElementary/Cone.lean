module

public import TopComb.Cech.MappingCylinderOrbits
public import TopComb.Cech.SmithGysinRank
public import TopComb.Cech.InfiniteSphere
public import TopComb.Cech.ProductFiberZero
public import TopComb.CechBorel.GysinCoefficients

/-!
# The cone of a finitistic space and its mod `p` Čech cohomology

The cone of a space `X` is the mapping cylinder of the map `X → pt`.

* `Cech.finitistic_mappingCylinder_const`: the cone of a finitistic space is finitistic. Near the
  vertex one member of a covering is used, and over a small open set `V` of `X` a finite chain of
  overlapping intervals;
* `Cech.isModCohomologyDisk_of_contractible`: if `Z` is paracompact, Hausdorff and contractible
  and `S ⊆ Z` is closed and a mod `p` Čech cohomology `r`-sphere, then `(Z, S)` is a mod `p` Čech
  cohomology `(r + 1)`-disk, by the exact sequence of the pair.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Sections
  III.6 and III.7.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.Smith TopComb.CechBorel unitInterval TauCeti TauCeti.MappingCylinder

namespace TopComb.Cech

universe u

section Finitistic

variable {X : Type u} [TopologicalSpace X]

/-- **Chains of intervals**: for an open covering `U` of `I × X` every point of `X` has an open
neighbourhood `V` and a number `n` such that every set `{(s, x) | x ∈ V, |s n - k| < 1}` lies in a
member of `U`. -/
theorem exists_interval_chain {ι : Type*} {U : ι → Set (I × X)} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ q, ∃ i, q ∈ U i) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ n : ℕ, ∀ k : ℕ, ∃ i, ∀ q : I × X, q.2 ∈ V →
      |(q.1 : ℝ) * n - k| < 1 → q ∈ U i := by
  have h₁ : ∀ s : I, ∃ i, ∃ (A : Set I) (B : Set X), IsOpen A ∧ IsOpen B ∧ s ∈ A ∧ x ∈ B ∧
      A ×ˢ B ⊆ U i := fun s => by
    obtain ⟨i, hi⟩ := hcov (s, x)
    exact ⟨i, isOpen_prod_iff.1 (hU i) s x hi⟩
  choose i A B hA hB hsA hxB hAB using h₁
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover A hA
    fun s _ => mem_iUnion.2 ⟨s, hsA s⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := I))
    (c := fun s : t => A s) (fun s => hA s) fun s hs => by
      obtain ⟨a, ha, hsa⟩ := mem_iUnion₂.1 (ht hs)
      exact mem_iUnion.2 ⟨⟨a, ha⟩, hsa⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  have hn0 : (0 : ℝ) < n := (div_pos two_pos hδ).trans hn
  refine ⟨⋂ s ∈ t, B s, isOpen_biInter_finset fun s _ => hB s,
    mem_iInter₂.2 fun s _ => hxB s, n, fun k => ?_⟩
  by_cases hk : ∃ s : I, |(s : ℝ) * n - k| < 1
  · obtain ⟨s, hs⟩ := hk
    obtain ⟨a, ha⟩ := hball s (mem_univ s)
    refine ⟨i a, fun q hq hqk => hAB a ⟨ha ?_, mem_iInter₂.1 hq a a.2⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h₂ : |((q.1 : ℝ) - s) * n| < 2 := by
      rw [abs_lt] at hs hqk ⊢
      constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hn0, ← lt_div_iff₀ hn0] at h₂
    exact h₂.trans ((div_lt_comm₀ hδ hn0).1 hn)
  · exact ⟨i 0, fun q _ hqk => (hk ⟨q.1, hqk⟩).elim⟩

/-- **The cone of a finitistic space is finitistic** (Bredon, Section III.6, p. 133, for the
notion): the cone is the mapping cylinder of the map `X → pt`. -/
theorem finitistic_mappingCylinder_const (hX : Finitistic X) (f : C(X, PUnit.{u + 1})) :
    Finitistic (MappingCylinder f) := by
  classical
  intro 𝒰
  obtain ⟨O, hO, hOv⟩ := 𝒰.exists_mem (mkBase f PUnit.unit)
  choose V hVo hxV n hn using exists_interval_chain (U := fun U : 𝒰.sets => mkCyl f ⁻¹' U)
    (fun U => (𝒰.isOpen U U.2).preimage (mkCyl f).continuous)
    (fun q => let ⟨U, hU, hq⟩ := 𝒰.exists_mem (mkCyl f q); ⟨⟨U, hU⟩, hq⟩)
  obtain ⟨𝒱, h𝒱, d, hd⟩ := hX (GCovering.ofSets (range V)
    (by rintro _ ⟨x, rfl⟩; exact hVo x)
    (eq_univ_of_forall fun x => mem_sUnion.2 ⟨_, ⟨x, rfl⟩, hxV x⟩))
  have h𝒱' : ∀ W : 𝒱.sets, ∃ x, (W : Set X) ⊆ V x := fun W => by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h𝒱 W W.2
    exact ⟨x, hx⟩
  choose c hc using h𝒱'
  -- the pieces over the members of `𝒱`
  let P : 𝒱.sets → ℕ → Set (MappingCylinder f) := fun W k =>
    mkCyl f '' {q | (q.1 : ℝ) < 1 ∧ q.2 ∈ (W : Set X) ∧ |(q.1 : ℝ) * n (c W) - k| < 1}
  have hPo : ∀ W k, IsOpen (P W k) := fun W k => by
    have h : IsOpen {q : I × X | |(q.1 : ℝ) * n (c W) - k| < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    exact MappingCylinder.isOpen_image_mkCyl (MappingCylinder.isOpen_lt_one.inter
      (((𝒱.isOpen W W.2).preimage continuous_snd).inter h)) fun q hq => hq.1
  let T : Set (Set (MappingCylinder f)) := insert O {S | ∃ W k, P W k = S}
  have hfloor : ∀ s : I, ∀ m : ℕ, |(s : ℝ) * m - ⌊(s : ℝ) * m⌋₊| < 1 := fun s m => by
    have h0 : 0 ≤ (s : ℝ) * m := mul_nonneg s.2.1 (Nat.cast_nonneg m)
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((s : ℝ) * m)
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨GCovering.ofSets T ?_ (eq_univ_of_forall fun m => ?_), ?_, 2 * (d + 1), ?_⟩
  · rintro _ (rfl | ⟨W, k, rfl⟩)
    exacts [𝒰.isOpen _ hO, hPo W k]
  · rcases MappingCylinder.eq_mkBase_or_eq_mkCyl m with ⟨⟨⟩, rfl⟩ | ⟨q, hq, rfl⟩
    · exact mem_sUnion.2 ⟨O, Or.inl rfl, hOv⟩
    · obtain ⟨W, hW, hqW⟩ := 𝒱.exists_mem q.2
      exact mem_sUnion.2 ⟨_, Or.inr ⟨⟨W, hW⟩, _, rfl⟩, q, ⟨hq, hqW, hfloor _ _⟩, rfl⟩
  · rintro _ (rfl | ⟨W, k, rfl⟩)
    · exact ⟨_, hO, Subset.rfl⟩
    · obtain ⟨U, hU⟩ := hn (c W) k
      refine ⟨U, U.2, ?_⟩
      rintro _ ⟨q, ⟨-, hq, hqk⟩, rfl⟩
      exact hU q (hc W hq) hqk
  · rintro s ⟨hs, m, hm⟩
    have hm' : ∀ Y ∈ s, m ∈ Y.val := fun Y hY => mem_iInter₂.1 hm Y hY
    -- at most two intervals over each member of `𝒱`, and the set at the vertex
    rcases MappingCylinder.eq_mkBase_or_eq_mkCyl m with ⟨y, rfl⟩ | ⟨q, hq, rfl⟩
    · refine (Finset.card_le_one.2 fun Y hY Y' hY' => ?_).trans (by omega)
      have hO' : ∀ Y ∈ s, Y.val = O := fun Y hY => by
        rcases Y.mem with h | ⟨W, k, h⟩
        · exact h
        · have h' := hm' Y hY
          rw [← h] at h'
          obtain ⟨q, hq, hqy⟩ := h'
          exact (MappingCylinder.mkCyl_ne_mkBase hq.1 y hqy).elim
      exact GCovering.Vertex.ext ((hO' Y hY).trans (hO' Y' hY').symm)
    · let F : 𝒱.Vertex × Bool → Set (MappingCylinder f) := fun a =>
        P ⟨a.1.val, a.1.mem⟩ (⌊(q.1 : ℝ) * n (c ⟨a.1.val, a.1.mem⟩)⌋₊ + a.2.toNat)
      have hF : ∀ Y ∈ s, Y.val ≠ O → ∃ a : 𝒱.Vertex × Bool, q.2 ∈ a.1.val ∧ F a = Y.val := by
        intro Y hY hYO
        obtain ⟨W, k, h⟩ := Y.mem.resolve_left hYO
        have h' := hm' Y hY
        rw [← h] at h'
        obtain ⟨q', ⟨-, hqW, hqk⟩, hqq⟩ := h'
        obtain rfl := MappingCylinder.eq_of_mkCyl_eq hq hqq
        have h1 := abs_lt.1 hqk
        have h0 : 0 ≤ (q'.1 : ℝ) * n (c W) := mul_nonneg q'.1.2.1 (Nat.cast_nonneg _)
        have h2 := Nat.floor_le h0
        have h3 := Nat.lt_floor_add_one ((q'.1 : ℝ) * n (c W))
        have h4 : ⌊(q'.1 : ℝ) * n (c W)⌋₊ < k + 1 := by
          have : (⌊(q'.1 : ℝ) * n (c W)⌋₊ : ℝ) < (k : ℝ) + 1 := by linarith
          exact_mod_cast this
        have h5 : k < ⌊(q'.1 : ℝ) * n (c W)⌋₊ + 2 := by
          have : (k : ℝ) < (⌊(q'.1 : ℝ) * n (c W)⌋₊ : ℝ) + 2 := by linarith
          exact_mod_cast this
        rcases (by omega : k = ⌊(q'.1 : ℝ) * n (c W)⌋₊ + 0 ∨
          k = ⌊(q'.1 : ℝ) * n (c W)⌋₊ + 1) with hk | hk
        · exact ⟨⟨⟨W, W.2, _, hqW⟩, false⟩, hqW, by rw [← h, hk]; rfl⟩
        · exact ⟨⟨⟨W, W.2, _, hqW⟩, true⟩, hqW, by rw [← h, hk]; rfl⟩
      by_cases hsO : ∃ Y ∈ s, Y.val ≠ O
      · obtain ⟨Y₀, hY₀, hY₀'⟩ := hsO
        have : Nonempty (𝒱.Vertex × Bool) := ⟨(hF Y₀ hY₀ hY₀').choose⟩
        choose! a ha haF using hF
        let s' := s.filter fun Y => Y.val ≠ O
        have hs' : s'.image (fun Y => (a Y).1) ∈ 𝒱.nerve := by
          refine ⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hY₀, hY₀'⟩)⟩, q.2,
            mem_iInter₂.2 fun W hW => ?_⟩
          obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hW
          exact ha Y (Finset.mem_filter.1 hY).1 (Finset.mem_filter.1 hY).2
        have h1 : s'.card ≤ 2 * (d + 1) := by
          rw [← Finset.card_image_of_injOn (f := a) fun Y hY Y' hY' h =>
            GCovering.Vertex.ext (by
              rw [← haF Y (Finset.mem_filter.1 hY).1 (Finset.mem_filter.1 hY).2, h,
                haF Y' (Finset.mem_filter.1 hY').1 (Finset.mem_filter.1 hY').2])]
          refine (Finset.card_le_card (t := s'.image (fun Y => (a Y).1) ×ˢ Finset.univ)
            fun z hz => ?_).trans ?_
          · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hz
            exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hY, Finset.mem_univ _⟩
          · rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
            exact Nat.mul_le_mul_left 2 (hd _ hs')
        have h2 : (s.filter fun Y => ¬ Y.val ≠ O).card ≤ 1 :=
          Finset.card_le_one.2 fun Y hY Y' hY' => GCovering.Vertex.ext
            ((not_not.1 (Finset.mem_filter.1 hY).2).trans
              (not_not.1 (Finset.mem_filter.1 hY').2).symm)
        have h3 := s.card_filter_add_card_filter_not fun Y => Y.val ≠ O
        change s'.card + _ = _ at h3
        omega
      · push Not at hsO
        refine (Finset.card_le_one.2 fun Y hY Y' hY' => ?_).trans (by omega)
        exact GCovering.Vertex.ext ((hsO Y hY).trans (hsO Y' hY').symm)

end Finitistic

section Disk

variable {p : ℕ} [Fact p.Prime] {Z : Type u} [TopologicalSpace Z] [T2Space Z]
  [ParacompactSpace Z]

/-- **The pair of a contractible space and a cohomology sphere is a cohomology disk**: if `Z` is
contractible, paracompact and Hausdorff and the closed set `S ⊆ Z` is a mod `p` Čech cohomology
`r`-sphere, then `(Z, S)` is a mod `p` Čech cohomology `(r + 1)`-disk. -/
theorem isModCohomologyDisk_of_contractible [ContractibleSpace Z] {S : Set Z} (hS : IsClosed S)
    {r : ℕ} (h : IsModCohomologySphere p S r) : IsModCohomologyDisk p Z S (r + 1) := by
  have hZ : IsModCohomologyDisk p Z ∅ 0 := isAcyclic_of_contractibleSpace.isModCohomologyDisk p
  have hne : S.Nonempty := nonempty_coe_sort.1 (nonempty_of_isModCohomologySphere h)
  have hz : ∀ i, Subsingleton (cohomology PUnit.{1} Z ∅ (Fp.{u} p) (i + 1)) := fun i =>
    subsingleton_of_rankENat_eq_zero (by rw [hZ (i + 1), ite_eq_right (by omega)]; rfl)
  have h0 := subsingleton_cohomology_zero_of_preconnected hne (Fp.{u} p)
  have hsurj : ∀ i, Function.Surjective (closedConnecting S (Fp.{u} p) i hS).hom := fun i x =>
    ((exact_closedPair₃ S (Fp.{u} p) i hS) x).1 (Subsingleton.elim (h := hz i) _ _)
  rintro (_ | _ | i)
  · rw [rankENat_eq_zero]
    simp
  · have hinj : Function.Injective (cohomologyRestriction S (Fp.{u} p) 0).hom := by
      refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
      obtain ⟨x, rfl⟩ := ((exact_closedPair₁ S (Fp.{u} p) 0 hS) y).1 hy
      rw [Subsingleton.elim x 0, map_zero]
    have h1 := rankENat_eq_add_of_shortExact hinj (exact_closedPair₂ S (Fp.{u} p) 0 hS) (hsurj 0)
    rw [h 0, hZ 0] at h1
    simp only [↓reduceIte, Nat.cast_add] at h1
    have h2 : ((if 0 = r then 1 else 0 : ℕ) : ℕ∞) = _ :=
      (WithTop.add_left_inj (ENat.natCast_ne_top 1)).1 h1
    rw [← h2]
    simp [eq_comm]
  · have hinj : Function.Injective (closedConnecting S (Fp.{u} p)
        (i + 1) hS).hom := by
      refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
      obtain ⟨x, rfl⟩ := ((exact_closedPair₂ S (Fp.{u} p)
        (i + 1) hS) y).1 hy
      rw [Subsingleton.elim (h := hz i) x 0, map_zero]
    rw [← rankENat_congr (LinearEquiv.ofBijective _ ⟨hinj, hsurj (i + 1)⟩), h (i + 1)]
    simp

end Disk

end TopComb.Cech
