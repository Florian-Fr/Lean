module

public import TopComb.Simplicial.OrientedChains
public import TopComb.Simplicial.Homology.Join
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Contractible

public section

/-!
# Homology of simplicial complexes joined by matching edges

When two layers with vanishing first homology are joined by matching edges,
a cycle is determined modulo boundaries by its coefficients on the matching edges. Their signed sum is zero.
Fixing one edge gives a free basis indexed by the other edges.
-/

noncomputable section

open CategoryTheory Finset Finsupp TopComb TopComb.SetChain
open scoped Classical

namespace MetricReconstruction

section Matching

variable {α ι : Type} [LinearOrder α]

/-- Faces whose vertices all lie on one side of a vertex coloring. -/
def ordinaryRipsSideFaces (K : AbstractSimplicialComplex α) (side : α → Bool) (v : Bool) :
    Set (Finset α) :=
  cxFaces K ∩ {s | ∀ x ∈ s, side x = v}

private theorem sideFaces_down (K : AbstractSimplicialComplex α) (side : α → Bool)
    (v : Bool) : ∀ s ∈ ordinaryRipsSideFaces K side v, ∀ t ⊆ s,
      t ∈ ordinaryRipsSideFaces K side v :=
  fun s hs t ht => ⟨cxFaces_down K s hs.1 t ht, fun x hx => hs.2 x (ht hx)⟩

omit [LinearOrder α] in
private theorem not_mem_both_sides (K : AbstractSimplicialComplex α) (side : α → Bool)
    {s : Finset α} (h₀ : s ∈ ordinaryRipsSideFaces K side false)
    (h₁ : s ∈ ordinaryRipsSideFaces K side true) (hs : s.Nonempty) : False := by
  obtain ⟨x, hx⟩ := hs
  exact Bool.false_ne_true ((h₀.2 x hx).symm.trans (h₁.2 x hx))

omit [LinearOrder α] in
private theorem color_cases (side : α → Bool) (s : Finset α) :
    (∀ x ∈ s, side x = false) ∨ (∀ x ∈ s, side x = true) ∨
      (∃ x ∈ s, side x = false) ∧ (∃ x ∈ s, side x = true) := by
  by_cases hf : ∃ x ∈ s, side x = false
  · by_cases ht : ∃ x ∈ s, side x = true
    · exact Or.inr (Or.inr ⟨hf, ht⟩)
    · exact Or.inl fun x hx => Bool.eq_false_iff.mpr fun h => ht ⟨x, hx, h⟩
  · exact Or.inr (Or.inl fun x hx => by cases h : side x <;> simp_all)

omit [LinearOrder α] in
private theorem supported_single {S : Set (Finset α)} {s : Finset α} {n : ℕ}
    (hs : s ∈ S) (hn : s.card = n) :
    supp ℤ S n (single s 1) :=
  Finsupp.single_mem_supported _ _ ⟨hs, hn⟩

private theorem matching_edge_injective (side : α → Bool) (a b : ι → α)
    (ha : ∀ i, side (a i) = false) (hb : ∀ i, side (b i) = true)
    (hinj : Function.Injective a) : Function.Injective fun i => ({a i, b i} : Finset α) := by
  intro i j hij
  change ({a i, b i} : Finset α) = {a j, b j} at hij
  have h : a i ∈ ({a j, b j} : Finset α) := by rw [← hij]; simp
  simp only [mem_insert, mem_singleton] at h
  rcases h with he | he
  · exact hinj he
  · exact (Bool.false_ne_true ((ha i).symm.trans ((congrArg side he).trans (hb j)))).elim

private theorem bd_oriented_pair (x y : α) :
    bd ℤ (oriented ℤ [x, y]) = single {y} 1 - single {x} 1 := by
  have hone (v : α) : oriented ℤ [v] = single {v} 1 := by
    simpa using oriented_of_pairwise ℤ (l := [v]) (by simp)
  by_cases h : x = y
  · subst y
    rw [oriented_of_not_nodup ℤ (by simp), map_zero, sub_self]
  · have hnodup : [x, y].Nodup := by simp [h]
    rw [bd_oriented ℤ hnodup]
    simp [Finset.sum_range_succ, hone, sub_eq_add_neg]

private theorem supported_oriented_pair {S : Set (Finset α)} {x y : α}
    (hs : x ≠ y → ({x, y} : Finset α) ∈ S) :
    supp ℤ S 2 (oriented ℤ [x, y]) := by
  by_cases h : x = y
  · subst y
    rw [oriented_of_not_nodup ℤ (by simp)]
    exact supp_zero ℤ S 2
  · rw [oriented_eq_smul]
    apply Submodule.smul_mem
    apply supported_single
    · simpa using hs h
    · simpa using card_pair h

/- An evaluation on the vertices of the upper side. A pure edge has zero evaluation on its
boundary, whereas an edge ordered from the lower to the upper side has evaluation one. -/
private def upperVertexSum (side : α → Bool) : (Finset α →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun s => if ∃ x ∈ s, side x = true then 1 else 0

omit [LinearOrder α] in
private theorem upperVertexSum_single (side : α → Bool) (x : α) :
    upperVertexSum side (single {x} 1) = if side x = true then 1 else 0 := by
  simp [upperVertexSum]

private theorem upperVertexSum_bd_pure (side : α → Bool) (S : Set (Finset α))
    (v : Bool) {z : Finset α →₀ ℤ}
    (hz : supp ℤ (S ∩ {s | ∀ x ∈ s, side x = v}) 2 z) :
    upperVertexSum side (bd ℤ z) = 0 := by
  have hz' : z = ∑ s ∈ z.support, single s (z s) := by
    exact (Finsupp.sum_single z).symm
  conv_lhs => rw [hz']
  rw [map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  obtain ⟨⟨_, hcol⟩, hcard⟩ := (supp_iff ℤ).mp hz s (Finsupp.mem_support_iff.mp hs)
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  have hcol' : side x = side y := by simpa using (hcol x (by simp)).trans (hcol y (by simp)).symm
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · rw [bd_single, bdFace_pair ℤ hlt, map_smul, map_sub, upperVertexSum_single,
      upperVertexSum_single, hcol', sub_self, smul_zero]
  · rw [Finset.pair_comm, bd_single, bdFace_pair ℤ hgt, map_smul, map_sub,
      upperVertexSum_single, upperVertexSum_single, hcol', sub_self, smul_zero]

omit [LinearOrder α] in
private theorem split_pure (K : AbstractSimplicialComplex α) (side : α → Bool) {n : ℕ}
    {z : Finset α →₀ ℤ} (hz : supp ℤ (cxFaces K) n z)
    (hp : ∀ s, z s ≠ 0 → (∀ x ∈ s, side x = false) ∨ (∀ x ∈ s, side x = true)) :
    ∃ z₀ z₁ : Finset α →₀ ℤ, z₀ + z₁ = z ∧
      supp ℤ (ordinaryRipsSideFaces K side false) n z₀ ∧
      supp ℤ (ordinaryRipsSideFaces K side true) n z₁ := by
  let z₀ := z.filter fun s => ∀ x ∈ s, side x = false
  let z₁ := z - z₀
  have hz₀ : supp ℤ (ordinaryRipsSideFaces K side false) n z₀ := by
    rw [supp_iff]
    intro s hs
    by_cases h : ∀ x ∈ s, side x = false
    · change z.filter _ s ≠ 0 at hs
      rw [Finsupp.filter_apply_pos _ _ h] at hs
      obtain ⟨hm, hc⟩ := (supp_iff ℤ).mp hz s hs
      exact ⟨⟨hm, h⟩, hc⟩
    · change z.filter _ s ≠ 0 at hs
      exact (hs (Finsupp.filter_apply_neg _ _ h)).elim
  have hz₁ : supp ℤ (ordinaryRipsSideFaces K side true) n z₁ := by
    rw [supp_iff]
    intro s hs
    by_cases h : ∀ x ∈ s, side x = false
    · change z s - z.filter _ s ≠ 0 at hs
      rw [Finsupp.filter_apply_pos _ _ h, sub_self] at hs
      exact (hs rfl).elim
    · have hs' : z s ≠ 0 := by
        change z s - z.filter _ s ≠ 0 at hs
        rwa [Finsupp.filter_apply_neg _ _ h, sub_zero] at hs
      obtain ⟨hsK, hsc⟩ := (supp_iff ℤ).mp hz s hs'
      exact ⟨⟨hsK, (hp s hs').resolve_left h⟩, hsc⟩
  have hsum : z₀ + z₁ = z := by simp [z₁]
  exact ⟨z₀, z₁, hsum, hz₀, hz₁⟩

/- Once no mixed edges occur in a cycle, its two pure summands are cycles individually:
their boundaries have disjoint vertex supports. -/
private theorem pure_cycles_are_boundaries (K : AbstractSimplicialComplex α) (side : α → Bool)
    (k : ℕ) (hk : 0 < k) {z : Finset α →₀ ℤ} (hz : supp ℤ (cxFaces K) (k + 1) z)
    (hbz : bd ℤ z = 0)
    (hp : ∀ s, z s ≠ 0 → (∀ x ∈ s, side x = false) ∨ (∀ x ∈ s, side x = true))
    (hzero : ∀ v, HZero ℤ (ordinaryRipsSideFaces K side v) k) :
    z ∈ boundaries ℤ (cxFaces K) k := by
  obtain ⟨z₀, z₁, hsum, hz₀, hz₁⟩ := split_pure K side hz hp
  have hb : bd ℤ z₀ = -(bd ℤ z₁) := by
    rw [eq_neg_iff_add_eq_zero, ← map_add, hsum, hbz]
  have hb₀ : bd ℤ z₀ = 0 := by
    ext s
    change bd ℤ z₀ s = 0
    by_contra hs
    obtain ⟨h₀, hc⟩ := (supp_iff ℤ).mp (supp_bd ℤ (sideFaces_down K side false) hz₀) s hs
    have hs' : bd ℤ z₁ s ≠ 0 := by simpa [hb, Finsupp.neg_apply] using hs
    have h₁ := ((supp_iff ℤ).mp (supp_bd ℤ (sideFaces_down K side true) hz₁) s hs').1
    exact not_mem_both_sides K side h₀ h₁ (Finset.card_pos.mp (by omega))
  have hb₁ : bd ℤ z₁ = 0 := by simpa [hb₀, eq_comm] using hb
  obtain ⟨w₀, hw₀, hbw₀⟩ := hzero false _ hz₀ hb₀
  obtain ⟨w₁, hw₁, hbw₁⟩ := hzero true _ hz₁ hb₁
  exact ⟨w₀ + w₁, supp_add ℤ (supp_mono ℤ Set.inter_subset_left hw₀)
    (supp_mono ℤ Set.inter_subset_left hw₁), by rw [map_add, hbw₀, hbw₁, hsum]⟩

/-- The first integral homology of two layers joined by matching edges. Each layer has
vanishing first homology, and each matching endpoint is joined to its layer's baseline
endpoint. The resulting homology is free on the matching edges other than the baseline. -/
def ordinaryRipsMatchingH1 (K : AbstractSimplicialComplex α) (side : α → Bool)
    (a b : ι → α) (i₀ : ι)
    (ha : ∀ i, side (a i) = false) (hb : ∀ i, side (b i) = true)
    (hinj : Function.Injective a)
    (hedge : ∀ i, ({a i, b i} : Finset α) ∈ K)
    (hleft : ∀ i, a i ≠ a i₀ → ({a i, a i₀} : Finset α) ∈ K)
    (hright : ∀ i, b i ≠ b i₀ → ({b i, b i₀} : Finset α) ∈ K)
    (hmixed : ∀ s ∈ K, (∃ x ∈ s, side x = false) → (∃ x ∈ s, side x = true) →
      ∃ i, s = {a i, b i})
    (hzero : ∀ v, HZero ℤ (ordinaryRipsSideFaces K side v) 1) :
    ((TauCeti.singularChains ℤ).obj (TopCat.of K.Realization)).homology 1 ≃ₗ[ℤ]
      ({i // i ≠ i₀} →₀ ℤ) := by
  let E (i : ι) : Finset α := {a i, b i}
  have hE : Function.Injective E := matching_edge_injective side a b ha hb hinj
  have hab (i : ι) : a i ≠ b i :=
    fun he => Bool.false_ne_true ((ha i).symm.trans ((congrArg side he).trans (hb i)))
  have heCard (i : ι) : (E i).card = 2 := card_pair (hab i)
  have mixed_not_pure (i : ι) (v : Bool) : ¬ (∀ x ∈ E i, side x = v) := by
    intro h
    exact Bool.false_ne_true
      ((ha i).symm.trans ((h (a i) (by simp [E])).trans
        ((h (b i) (by simp [E])).symm.trans (hb i))))
  let P := Finsupp.lcomapDomain (R := ℤ) (M := ℤ) (E ∘ (Subtype.val : {i // i ≠ i₀} → ι))
    (hE.comp Subtype.val_injective)
  have hfaces {n : ℕ} {z : Finset α →₀ ℤ} (hz : supp ℤ (cxFaces K) n z)
      (hvanish : ∀ i, z (E i) = 0) :
      ∀ s, z s ≠ 0 → (∀ x ∈ s, side x = false) ∨ (∀ x ∈ s, side x = true) := by
    intro s hs
    rcases color_cases side s with hf | ht | ⟨hf, ht⟩
    · exact Or.inl hf
    · exact Or.inr ht
    · rcases ((supp_iff ℤ).mp hz s hs).1 with h | h
      · simp [h] at hf
      · obtain ⟨i, hi⟩ := hmixed s h hf ht
        exact False.elim (hs (by rw [hi]; exact hvanish i))
  have hPbd : boundaries ℤ (cxFaces K) 1 ≤ LinearMap.ker P := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hwz (i : ι) : w (E i) = 0 := by
      by_contra hn
      have h := ((supp_iff ℤ).mp hw (E i) hn).2
      rw [heCard] at h
      omega
    obtain ⟨w₀, w₁, heq, hw₀, hw₁⟩ := split_pure K side hw (hfaces hw hwz)
    rw [LinearMap.mem_ker, ← heq, map_add, map_add]
    ext i
    change bd ℤ w₀ (E i.1) + bd ℤ w₁ (E i.1) = 0
    have hzero (v : Bool) {w' : Finset α →₀ ℤ}
        (h : supp ℤ (ordinaryRipsSideFaces K side v) 3 w') :
        bd ℤ w' (E i.1) = 0 := by
      by_contra hn
      exact mixed_not_pure i.1 v
        (((supp_iff ℤ).mp (supp_bd ℤ (sideFaces_down K side v) h) _ hn).1.2)
    rw [hzero false hw₀, hzero true hw₁, add_zero]
  let Q := (boundaries ℤ (cxFaces K) 1).liftQ P hPbd
  let f : RedHom ℤ (cxFaces K) 1 →ₗ[ℤ] ({i // i ≠ i₀} →₀ ℤ) :=
    Q.comp ((cycles ℤ (cxFaces K) 1).map (boundaries ℤ (cxFaces K) 1).mkQ).subtype
  have f_class (z : cycles ℤ (cxFaces K) 1) : f (homClass ℤ (cxFaces K) 1 z) = P z.1 := rfl
  have hfi : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro w hw
    obtain ⟨⟨z, hz, hbz⟩, rfl⟩ := homClass_surjective (R := ℤ) (S := cxFaces K) 1 w
    rw [LinearMap.mem_ker, f_class] at hw
    have hvanish (i : ι) (hi : i ≠ i₀) : z (E i) = 0 := by
      exact DFunLike.congr_fun hw ⟨i, hi⟩
    have hb0 : z (E i₀) = 0 := by
      let u := z - single (E i₀) (z (E i₀))
      have huz (i : ι) : u (E i) = 0 := by
        by_cases hi : i = i₀
        · subst i; simp [u]
        · simp [u, hvanish i hi, single_eq_of_ne (fun h => hi (hE h))]
      have hus : supp ℤ (cxFaces K) 2 u := supp_sub ℤ hz
        (Finsupp.single_mem_supported _ _ ⟨Or.inr (hedge i₀), heCard i₀⟩)
      obtain ⟨u₀, u₁, heq, hu₀, hu₁⟩ := split_pure K side hus (hfaces hus huz)
      have hu : upperVertexSum side (bd ℤ u) = 0 := by
        rw [← heq, map_add, map_add, upperVertexSum_bd_pure side _ false hu₀,
          upperVertexSum_bd_pure side _ true hu₁, add_zero]
      have hor : oriented ℤ [a i₀, b i₀] =
          (oriented ℤ [a i₀, b i₀] (E i₀)) • single (E i₀) 1 := by
        simpa [E] using oriented_eq_smul ℤ [a i₀, b i₀]
      have heval : upperVertexSum side (bd ℤ (oriented ℤ [a i₀, b i₀])) = 1 := by
        rw [bd_oriented_pair, map_sub, upperVertexSum_single, upperVertexSum_single]
        simp [ha, hb]
      rw [hor, map_smul, map_smul] at heval
      change upperVertexSum side (bd ℤ (z - single (E i₀) (z (E i₀)))) = 0 at hu
      rw [map_sub, hbz, map_sub, map_zero, zero_sub, ← neg_eq_zero, neg_neg] at hu
      rw [← smul_single_one, map_smul, map_smul, smul_eq_mul, mul_eq_zero] at hu
      exact hu.resolve_right (fun he => by rw [he, smul_zero] at heval; exact zero_ne_one heval)
    have hzall (i : ι) : z (E i) = 0 := by
      by_cases hi : i = i₀
      · simpa [hi] using hb0
      · exact hvanish i hi
    exact homClass_eq_zero_iff.mpr (pure_cycles_are_boundaries K side 1 (by decide) hz hbz
      (hfaces hz hzall) hzero)
  have hfs (c : {i // i ≠ i₀} →₀ ℤ) : c ∈ LinearMap.range f := by
    induction c using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add c d hc hd => exact Submodule.add_mem _ hc hd
    | single i r =>
      let z := oriented ℤ [a i, b i] - oriented ℤ [a i₀, b i₀] -
        oriented ℤ [a i, a i₀] + oriented ℤ [b i, b i₀]
      have hz : z ∈ cycles ℤ (cxFaces K) 1 := by
        rw [mem_cycles]
        refine ⟨supp_add ℤ (supp_sub ℤ (supp_sub ℤ
          (supported_oriented_pair (fun _ => Or.inr (hedge i)))
          (supported_oriented_pair (fun _ => Or.inr (hedge i₀))))
          (supported_oriented_pair (fun h => Or.inr (hleft i h))))
          (supported_oriented_pair (fun h => Or.inr (hright i h))), ?_⟩
        simp only [z, map_add, map_sub, bd_oriented_pair]
        abel
      let σ := oriented ℤ [a i, b i] (E i)
      have hσ : σ = 1 ∨ σ = -1 := by
        simpa [σ, E] using oriented_apply_toFinset_eq_or ℤ (l := [a i, b i]) (by simp [hab])
      refine ⟨(r * σ) • homClass ℤ (cxFaces K) 1 ⟨z, hz⟩, ?_⟩
      rw [map_smul, f_class]
      ext j
      change (r * σ) * z (E j) = _
      have hj0 : E j.1 ≠ E i₀ := fun h => j.2 (hE h)
      have hjLeft : E j.1 ≠ ([a i, a i₀] : List α).toFinset := by
        intro h
        apply mixed_not_pure j false
        rw [h]
        simp [ha]
      have hjRight : E j.1 ≠ ([b i, b i₀] : List α).toFinset := by
        intro h
        apply mixed_not_pure j true
        rw [h]
        simp [hb]
      have hj0' : E j.1 ≠ ([a i₀, b i₀] : List α).toFinset := by simpa [E] using hj0
      simp only [z, Finsupp.add_apply, Finsupp.sub_apply, oriented_apply_of_ne ℤ hj0',
        oriented_apply_of_ne ℤ hjLeft, oriented_apply_of_ne ℤ hjRight, sub_zero, add_zero]
      by_cases hji : j = i
      · subst j
        change (r * σ) * σ = single i r i
        rcases hσ with h | h <;> simp [h]
      · have hj : E j.1 ≠ ([a i, b i] : List α).toFinset := by
          intro h
          exact hji (Subtype.ext (hE (by simpa [E] using h)))
        rw [oriented_apply_of_ne ℤ hj, mul_zero, single_eq_of_ne hji]
  exact (redHomSingularLinearEquiv K ℤ 0).symm.trans (LinearEquiv.ofBijective f ⟨hfi, hfs⟩)

/-- Vanishing for a monochromatic layer follows from contractibility of its induced
subcomplex. The two chain presentations differ only in the vertex type. -/
theorem ordinaryRipsSideFaces_hZero_succ_of_contractible (K : AbstractSimplicialComplex α)
    (side : α → Bool) (v : Bool) (m : ℕ)
    [ContractibleSpace (K.restrict {x | side x = v}).Realization] :
    HZero ℤ (ordinaryRipsSideFaces K side v) (m + 1) := by
  let V : Set α := {x | side x = v}
  let : DecidablePred (· ∈ V) := Classical.decPred _
  let L := K.restrict V
  let emb : V → α := Subtype.val
  have hemb : Function.Injective emb := Subtype.val_injective
  have hsend (s : Finset V) (hs : s ∈ cxFaces L) :
      s.image emb ∈ ordinaryRipsSideFaces K side v := by
    refine ⟨?_, ?_⟩
    · rcases hs with h | h
      · exact Or.inl (by simp [h])
      · apply Or.inr
        have heq : s.image emb = @Finset.image V α (Classical.decEq α) Subtype.val s := by
          ext x
          simp only [Finset.mem_image]
          rfl
        rw [heq]
        exact (AbstractSimplicialComplex.mem_restrict_iff K V s).mp h
    · intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.2
  let F := chainMap ℤ emb
  have hsingle (s : Finset V) (r : ℤ) : F (single s r) = single (s.image emb) r := by
    have hsort : ((s.sort (· ≤ ·)).map emb).Pairwise (· < ·) :=
      (List.sortedLT_iff_pairwise.mp s.sortedLT_sort).map emb (by intro x y h; exact h)
    have heq : ((s.sort (· ≤ ·)).map emb).toFinset = s.image emb := by
      ext x
      simp
    change chainMap ℤ emb (single s r) = _
    rw [chainMap_single, oriented_of_pairwise ℤ hsort, heq, smul_single_one]
  have hF (z : Finset V →₀ ℤ) :
      F z = Finsupp.lmapDomain ℤ ℤ (Finset.image emb) z := by
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add c d hc hd => rw [map_add, map_add, hc, hd]
    | single t r => rw [hsingle, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hFi : Function.Injective F := by
    intro x y heq
    rw [hF, hF] at heq
    exact Finsupp.mapDomain_injective (Finset.image_injective hemb) heq
  have hlift (n : ℕ) :
      Finsupp.supported ℤ ℤ (faces (ordinaryRipsSideFaces K side v) n) ≤
        (Finsupp.supported ℤ ℤ (faces (cxFaces L) n)).map F := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, ⟨⟨hs, hV⟩, hc⟩, rfl⟩
    let t := s.subtype (· ∈ V)
    have heq : t.image emb = s := by
      have hV' : ∀ x ∈ s, x ∈ V := hV
      simpa only [t, emb, Finset.map_eq_image, Function.Embedding.coe_subtype] using
        Finset.subtype_map_of_mem hV'
    have htc : t.card = n := by
      rw [← Finset.card_image_of_injective t hemb, heq, hc]
    have hts : t ∈ cxFaces L := by
      rcases hs with h | h
      · exact Or.inl (Finset.card_eq_zero.mp (by
          rw [← Finset.card_image_of_injective t hemb, heq, h, Finset.card_empty]))
      · apply Or.inr
        apply (AbstractSimplicialComplex.mem_restrict_iff K V t).mpr
        have heq' : @Finset.image V α (Classical.decEq α) Subtype.val t = t.image emb := by
          ext x
          simp only [Finset.mem_image]
          rfl
        rwa [heq', heq]
    exact ⟨single t 1, supported_single hts htc, by rw [hsingle, heq]⟩
  have hL : HZero ℤ (cxFaces L) (m + 1) :=
    (isZero_singularHomology_iff_hZero ℤ (K := L) m).mp
      (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ)
        (TopCat.of L.Realization) (Nat.succ_ne_zero m))
  intro z hz hbz
  obtain ⟨z', hz', rfl⟩ := hlift (m + 1 + 1) hz
  have hb' : bd ℤ z' = 0 := by
    apply hFi
    change chainMap ℤ emb (bd ℤ z') = chainMap ℤ emb 0
    rw [← bd_chainMap ℤ hemb, map_zero]
    exact hbz
  obtain ⟨w', hw', hbw'⟩ := hL _ hz' hb'
  refine ⟨F w', supp_chainMap ℤ hemb hsend hw', ?_⟩
  change bd ℤ (chainMap ℤ emb w') = chainMap ℤ emb z'
  rw [bd_chainMap ℤ hemb, hbw']

/-- The first simplicial homology of a monochromatic layer is zero when its induced subcomplex
is contractible. -/
theorem ordinaryRipsSideFaces_hZero_of_contractible (K : AbstractSimplicialComplex α)
    (side : α → Bool) (v : Bool) [ContractibleSpace (K.restrict {x | side x = v}).Realization] :
    HZero ℤ (ordinaryRipsSideFaces K side v) 1 :=
  ordinaryRipsSideFaces_hZero_succ_of_contractible K side v 0

/-- In degrees at least two, if every simplex has only one color and each layer's homology
vanishes in that degree, the singular homology of the entire complex vanishes there. -/
theorem ordinaryRipsMatchingHigherHomology (K : AbstractSimplicialComplex α) (side : α → Bool)
    (n : ℕ)
    (hpure : ∀ s ∈ K, s.card = n + 3 →
      (∀ x ∈ s, side x = false) ∨ (∀ x ∈ s, side x = true))
    (hzero : ∀ v, HZero ℤ (ordinaryRipsSideFaces K side v) (n + 2)) :
    Limits.IsZero (((TauCeti.singularChains ℤ).obj (TopCat.of K.Realization)).homology (n + 2)) := by
  apply (isZero_singularHomology_iff_hZero ℤ (K := K) (n + 1)).mpr
  intro z hz hbz
  apply pure_cycles_are_boundaries K side (n + 2) (by omega) hz hbz _ hzero
  intro s hs
  obtain ⟨hm, hc⟩ := (supp_iff ℤ).mp hz s hs
  rcases hm with h | h
  · simp [h] at hc
  · exact hpure s h hc

end Matching

/-- Removing zero from `[0, 1]` gives the half-open interval `(0, 1]`. -/
def nonzeroIccEquivIoc :
    {i : Set.Icc (0 : ℝ) 1 // i ≠ (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)} ≃
      Set.Ioc (0 : ℝ) 1 where
  toFun i := ⟨i.1, lt_of_le_of_ne i.1.2.1 (fun h => i.2 (Subtype.ext h.symm)), i.1.2.2⟩
  invFun i := ⟨⟨i.1, i.2.1.le, i.2.2⟩, fun h => i.2.1.ne' (congrArg Subtype.val h)⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

end MetricReconstruction
